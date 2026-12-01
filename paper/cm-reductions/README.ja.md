# Gross 格子の五年研究計画　第1回研究成果

2026年11月30日～12月1日（日本時間）。著者は Hiroki Sugishita。まず [日本語の研究報告](research-report.ja.pdf) に、五つの問い、今回の成果、残った問題、先行研究との関係をまとめています。

## 先に読む二つの原稿

1. [短い CM 判別式の共通還元](common-cm-helly.pdf) は、惰性を仮定し、判別式の絶対値が標数未満なら、共通の幾何根は5個ずつ、共通の素体上の根は4個ずつの検査で決まることを示す英文草稿です。どちらも最良です。共通の非有理根だけを求める場合は、全標数を通して通用する検査数は無界です。幾何根での三つの短い境界については、各上界と具体的反例が無条件で、境界への漸近的な到達に Schinzel の仮説 H を用います。
2. [平方根規模での非有理共通根](nonrational-cm-window.pdf) は、上限を C√p に固定したときの正確な検査数を求めます。各 C > 0 に対して十分大きい全ての標数で、必要数は C ≤ 10 なら2、10 < C ≤ 70 なら3、70 < C ≤ 770 なら4です。以後は5から始まる連続する素数の積の2倍を厳密に超えるごとに、一つずつ増えます。全標数への移行には、有理な点の合同条件付き等分布と平方因子の評価を使います。

## 計画の各テーマ

| 問い | 英文草稿 |
|---|---|
| 一つの型に最初の基本 CM が現れる位置と分布 | [全型の典型分布](first-fundamental-cm.pdf) |
| 素体上の点に限定したときの分布・平均・裾 | [有理な超特異点の最小基本 CM](rational-working-paper.pdf) |
| 指定した巡回同種写像と一緒に CM を持ち上げる | [一つの同種写像の最小基本 CM](cm-lifts-isogenies.pdf) |
| どちらの型から測るかで最初の識別がどう変わるか | [有向識別を遅らせる明示族](directed-cm-recognition.pdf) |
| 存在が分かる判別式だけで一つの型を特定する | [陽性条件による識別](positive-cm-identification.pdf) |
| 複数の型が同じ判別式を持ちはじめる標本サイズ | [基本 CM の共有](shared-cm-discriminants.pdf) |
| 表現数の整数関係、Hecke 作用、中心値 | [整数行格子と Hecke 作用](integral-cm-rows.pdf) |
| 通常のノルム表現数が相手を最初に超える次数 | [通常ノルムの初超過](ordinary-norm-excess.pdf)。全証明の各場合は検算資料の `signed/` に収録 |

## データと再現

- [共通の有理根を残す最小例](small-common-root-examples.ja.md) は、三つの判別式でこの現象が起こる最初の標数137、四つで起こる最初の標数5101を示す追加資料です。類多項式から最小性を再計算する[検証コード](verify-small-common-roots.py)とともに、この配布フォルダーに収録しています。
- [研究資料・LaTeX・検証コード](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-research-evidence-author-edition.zip) に全10英文原稿と日本語報告、証明、明示例、固定入力、再計算手順を収録しています。展開後の `README.ja.md` と `verify.py` が入口です。
- [全6,540標数の型別データ](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-census-data.zip) は素数5～65,521の8,710,678型を含みます。各型の最初の基本 CM 判別式は全件で確定しています。二番目以降の欄で打切りがある場合は、同梱の列仕様に従います。
- [研究資料の SHA-256](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-research-evidence-author-edition.sha256) と[型別データの SHA-256](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/SHA256SUMS.txt) で、各ZIPを照合できます。

初回の未査読研究草稿を公開したものです。外部査読・投稿・優先権の確認は残っています。計画第4課題で、短い基本判別式の行だけから全整数行格子が生成されるかという全素数の等号も未解決です。公開元の基準版は [Gross 格子リポジトリの固定コミット](https://github.com/sugish/gross-lattice-crossings/tree/8a153274ae26c2ff5c19b29a8e3a94ce956dfd56) です。

[2026年12月からの5年計画](gross-cm-program-2026-2031.ja.pdf) ・ [データの出典と利用条件](PROVENANCE.md)

初回草稿に至るまでの殻の識別、初交差、極値型の計算、次数2の核に関する予備例は、[以前の結果](earlier-results.ja.md)と[証明・コードの補足アーカイブ](https://github.com/sugish/gross-lattice-crossings/releases/download/cm-research-2026-12-01/gross-prior-research.zip)に収録しています。各ノートの未解決問題は、その執筆時点のものです。
