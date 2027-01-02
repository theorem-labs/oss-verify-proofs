(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_trans.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 109 of its 315 lines of code are new or changed and 354 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_poison R_setshadow R_leaves R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_trans () := KReplay.lz_vm "##cgI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Frame3ivlI!svd1B8RT_state4rtsA00I45stdpp9bitvector;definitions2bv00K!u]+7Numbers7BinNums1N02!sD=8positive!sKI3!vm<6option!vog1B6RT_rep7sec_rep!wjo5munch!sxpwmono!sxi6ImageA5bsegsC!yajtrans9sec_avoid!x125Logic3and!{sk4Step8rw_cell!u<h;R_glue_defs<i_sec_chunksK!~<A2I!xViCells4cell00K!syt1C!~>@7Z_to_bvC!#3`n5l_PAB!syp3lay!wVB1!x{s:!x{%nres!uBp8!s|+56Stdlib6ZArith6BinInt1Z6of_natC!#5f;length!#8]o5sec!#:Rh!w}/sec!w]s;!w]%mutex!|>u4!#;3=Z01!wy<3add!sa@2!tzu5!{x<3nat!#<c-!sE71!#7R72ex!#7Qj3Arr6u64arr!t9:q00I!vR?0!{h,5Lists7ListDef6firstn!sE;3map!{-p4s_mb!#3fypage!t%g:R!su$!|1-ran!t%i!#;i5sortedI!yx@0!uMybylog!t%r=i_gstat_alloc!#F+F1!tPr!#8d$ame!zwktrans4dsjl!sxp!tv$lits!#3'h!#Fe$=disjoint_from!#6c<mulK!#E8;1!t`oB!#E9&!ul%port!vep7dsj_sub!s{tl_in!vB82or!#8B3!#Az,prod!#OQ-!sF81C4!wa&!#6o$4List2I!t?:eq!sW-9micromega;ZifyClasses7rew_iff!sMB5mkrelC!t477iff_sy!yK44Znat5Nat2Z7inj!t3$!sI=9is_nonneg!z;<2leI!tt5:ZM!u#,!sW$!x3$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKin!#7k<4uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!|K?!sF$1!t@A=!t@0C!y7<4find!|>B;!|e&_rev!|D88!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!~DEapp!y:E3!sIE!#8ZjCells:!#8W$size!#6X;2!#5Y9x!tYk3Arr@!#Gt$!#:1,!xJ8eq_ind_r!vEE5!#4T?1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma dsj_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; intros a n a' n' H H1 H2; cbn in *; [exact I|].
  destruct H as [H3 H4]. split; [lia|]. exact (IH _ _ _ _ H4 H1 H2).
Qed.

Lemma dsj_app : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 a n H1 H2; cbn in *; [exact H2|]. split; [exact (proj1 H1)| exact (IH _ _ _ (proj2 H1) H2)]. Qed.

Lemma outside_app : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|]. split; [exact (proj1 H1)| exact (IH _ _ (proj2 H1) H2)]. Qed.

Lemma farun_len : forall k, Z.of_nat (length (farun k)) = Z.max 0 k.
Proof. intros k. unfold farun. rewrite repeat_length. lia. Qed.
Lemma fdrun_len : forall k, Z.of_nat (length (fdrun k)) = Z.max 0 k.
Proof. intros k. unfold fdrun. rewrite repeat_length. lia. Qed.

Ltac cs_size := cbn [cells_size csize Nat.add length] in *.

Definition reg_avoid (W : list ivl) (SB c : Z) (r : regst) : Prop :=
  let auser := ClassSize c * Z.of_nat (length (r_st r)) in
  disjoint_from W (rinfo (RIS_of SB) c) 120 /\ disjoint_from W (fa SB c) (r_mfa r)
  /\ disjoint_from W (shad (rb SB c + auser)) (Z.max 0 ((r_muser r - auser) / 8)).

Lemma reg_rep_transport : forall W SB c r (m m' : mem), reg_rep SB c r m -> munch W m m' -> wmono bsegs m m' ->
  reg_avoid W SB c r -> reg_rep SB c r m'.
Proof.
  intros W SB c r m m' H MU WM (A1 & A2 & A3).
  destruct H as (L & C & (rand & exh & pad & nal & nfr & r0 & r1 & r2 & r3 & T) & (ws & F & Hws & Hpre) & S1 & B & S2).
  unfold ri_lock, ri_core, ri_tail in *.
  split; [apply (rw_cells_transport bsegs W m m' _ _ L MU WM); cs_size; eapply dsj_sub; [exact A1| |]; lia|].
  split; [apply (rw_cells_transport bsegs W m m' _ _ C MU WM); cs_size; eapply dsj_sub; [exact A1| |]; lia|].
  split; [exists rand, exh, pad, nal, nfr, r0, r1, r2, r3; apply (rw_cells_transport bsegs W m m' _ _ T MU WM); cs_size;
          eapply dsj_sub; [exact A1| |]; lia|].
  split; [exists ws; split; [|split; [exact Hws | exact Hpre]]; unfold fl_arr in *;
          apply (u32arr_transport bsegs W m m' _ _ F MU WM); rewrite Hws; exact A2|].
  split; [exact (stk_wmono m m' _ _ S1 WM)|].
  split; [apply (bytes_at_transport bsegs W m m' _ _ B MU); rewrite farun_len; exact A3|].
  exact (shw_rep_wmono m m' SB c S2 WM).
Qed.

Definition pclass_avoid (W : list ivl) (T c : Z) : Prop := disjoint_from W (pc_addr T c) 80.

Lemma pclass_rep_transport : forall W T c init l (m m' : mem), pclass_rep T c init l m -> munch W m m' -> wmono bsegs m m' ->
  pclass_avoid W T c -> pclass_rep T c init l m'.
Proof.
  intros W T c init l m m' (P & chs & U & Hl & Hp) MU WM A. unfold pc_cells in *.
  split; [apply (rw_cells_transport bsegs W m m' _ _ P MU WM); cs_size; eapply dsj_sub; [exact A| |]; lia|].
  exists chs. split; [|split; [exact Hl | exact Hp]]. apply (u32arr_transport bsegs W m m' _ _ U MU WM). rewrite Hl.
  eapply dsj_sub; [exact A| |]; lia.
Qed.

Definition pchunk_avoid (W : list ivl) (SB c : Z) (i : nat) (st : ckst) : Prop :=
  let AB := p_abeg SB c i in let S := ClassSize c in
  match st with
  | CkIdle | CkBatch => disjoint_from W (shad AB) (Z.max 0 (S / 8))
  | CkAlloc n =>
      disjoint_from W (AB + rz_size n - 16) 16 /\ (16 < rz_size n -> disjoint_from W AB 16)
      /\ disjoint_from W (shad AB) (Z.of_nat (length (farun (rz_size n / 8) ++ ushadow n)))
      /\ disjoint_from W (shad (AB + rz_size n + ru8 n)) (Z.max 0 ((S - rz_size n - ru8 n) / 8))
  | CkQuar n =>
      disjoint_from W (AB + rz_size n - 16) 24 /\ (16 < rz_size n -> disjoint_from W AB 16)
      /\ disjoint_from W (shad AB) (Z.of_nat (length (farun (rz_size n / 8) ++ fdrun (ru8 n / 8) ++ farun ((S - rz_size n - ru8 n) / 8))))
  end.

Lemma ahdr_transport : forall W (m m' : mem) M n, ahdr m M n -> munch W m m' -> wmono bsegs m m' -> disjoint_from W M 16 -> ahdr m' M n.
Proof.
  intros W m m' M n (b1 & ctx & Hb & H) MU WM A. exists b1, ctx. split; [exact Hb|].
  apply (rw_cells_transport bsegs W m m' _ _ H MU WM). cs_size. exact A.
Qed.
Lemma qhdr3_transport : forall W (m m' : mem) M n, qhdr3 m M n -> munch W m m' -> wmono bsegs m m' -> disjoint_from W M 24 -> qhdr3 m' M n.
Proof.
  intros W m m' M n (b1 & ctx & fid & Hb & H) MU WM A. exists b1, ctx, fid. split; [exact Hb|].
  apply (rw_cells_transport bsegs W m m' _ _ H MU WM). cs_size. exact A.
Qed.
Lemma lch_transport : forall W (m m' : mem) AB M, lch m AB M -> munch W m m' -> wmono bsegs m m' -> disjoint_from W AB 16 -> lch m' AB M.
Proof. intros W m m' AB M H MU WM A. apply (rw_cells_transport bsegs W m m' _ _ H MU WM). cs_size. exact A. Qed.

Lemma pchunk_transport : forall W SB c i st (m m' : mem), pchunk SB c i st m -> munch W m m' -> wmono bsegs m m' ->
  pchunk_avoid W SB c i st -> pchunk SB c i st m'.
Proof.
  intros W SB c i st m m' H MU WM A. unfold pchunk, pchunk_avoid in *. destruct st as [|n|n|].
  - destruct H as [S B]. split; [exact (stk_wmono m m' _ _ S WM)|]. unfold pshadow_idle in *.
    apply (bytes_at_transport bsegs W m m' _ _ B MU). rewrite farun_len. exact A.
  - destruct H as (Wr & Hh & Hl & B1 & B2). destruct A as (A1 & A2 & A3 & A4).
    split; [exact (wr_at_wmono m m' _ _ Wr WM)|]. split; [exact (ahdr_transport W m m' _ _ Hh MU WM A1)|].
    split; [intros Hr; exact (lch_transport W m m' _ _ (Hl Hr) MU WM (A2 Hr))|].
    split; [apply (bytes_at_transport bsegs W m m' _ _ B1 MU); exact A3|].
    apply (bytes_at_transport bsegs W m m' _ _ B2 MU). rewrite farun_len. exact A4.
  - destruct H as (Wr & Hh & Hl & B1). destruct A as (A1 & A2 & A3).
    split; [exact (wr_at_wmono m m' _ _ Wr WM)|]. split; [exact (qhdr3_transport W m m' _ _ Hh MU WM A1)|].
    split; [intros Hr; exact (lch_transport W m m' _ _ (Hl Hr) MU WM (A2 Hr))|].
    unfold pshadow_quar in *. apply (bytes_at_transport bsegs W m m' _ _ B1 MU). exact A3.
  - unfold pshadow_idle in *. apply (bytes_at_transport bsegs W m m' _ _ H MU). rewrite farun_len. exact A.
Qed.

Definition schunk_avoid (W : list ivl) (s : secst) : Prop :=
  let mb := s_mb s in let msz := smsz (s_n s) in let AB := mb + 4096 in let M := AB + 2032 in let n := s_n s in
  disjoint_from W mb 32 /\ disjoint_from W AB 16 /\ disjoint_from W M (if s_quar s then 24 else 16)
  /\ disjoint_from W (shad mb) (Z.max 0 ((4096 + 2048) / 8))
  /\ disjoint_from W (shad (AB + 2048)) (Z.of_nat (length (if s_quar s then fdrun (ru8 n / 8) else ushadow n)))
  /\ disjoint_from W (shad (AB + 2048 + ru8 n)) (Z.max 0 ((msz - 4096 - 2048 - ru8 n) / 8)).

Lemma schunk_transport : forall W k s (m m' : mem), schunk k s m -> munch W m m' -> wmono bsegs m m' ->
  schunk_avoid W s -> schunk k s m'.
Proof.
  intros W k s m m' H MU WM (A1 & A2 & A3 & A4 & A5 & A6). unfold schunk in *.
  destruct H as (Hs & Wr & Hl & Hh & S & B1 & B2 & B3).
  split; [unfold shdr in *; apply (rw_cells_transport bsegs W m m' _ _ Hs MU WM); cs_size; exact A1|].
  split; [exact (wr_at_wmono m m' _ _ Wr WM)|]. split; [exact (lch_transport W m m' _ _ Hl MU WM A2)|].
  split; [destruct (s_quar s); [exact (qhdr3_transport W m m' _ _ Hh MU WM A3) | exact (ahdr_transport W m m' _ _ Hh MU WM A3)]|].
  split; [exact (stk_wmono m m' _ _ S WM)|].
  split; [apply (bytes_at_transport bsegs W m m' _ _ B1 MU); rewrite farun_len; exact A4|].
  split; [apply (bytes_at_transport bsegs W m m' _ _ B2 MU); exact A5|].
  apply (bytes_at_transport bsegs W m m' _ _ B3 MU). rewrite farun_len. exact A6.
Qed.

Definition dsjl (W : list ivl) (l : list (Z * Z)) : Prop := Forall (fun r => disjoint_from W (fst r) (snd r)) l.
Lemma dsjl_in : forall W l a n, dsjl W l -> In (a, n) l -> disjoint_from W a n.
Proof. intros W l a n H Hin. exact (proj1 (Forall_forall _ _) H (a, n) Hin). Qed.
Ltac in_lit := repeat (first [ left; reflexivity | right ]).

Ltac dsj_lit H := match goal with |- disjoint_from ?W ?a ?n => eapply (dsj_sub W a _ a n); [eapply (dsjl_in _ _ a _ H); in_lit | lia | lia] end.
Ltac rwc_lit H := eapply rw_cells_transport; [eassumption | eassumption | eassumption |]; cs_size; dsj_lit H.

Ltac rwc_litX H X := eapply (rw_cells_transport bsegs _ _ _ _ _ X); [eassumption | eassumption |]; cs_size; dsj_lit H.

Definition sec_lits : list (Z * Z) :=
  [(i_sec_chunks, 8); (i_sec_nres, 16); (i_sec_mutex, 1); (i_sec_mutex + 1, 3); (i_sec_page, 8); (i_sec_range, 8); (i_sec_sorted, 40);
   (i_sec_bylog, 512); (i_gstat_alloc, 16); (0xc8a58, 8); (0xca920, 8)].
Definition sec_avoid (W : list ivl) (Σ : rtsA) : Prop := dsjl W sec_lits /\ disjoint_from W (l_PAB (lay Σ)) (8 * sec_nres Σ).

Lemma sec_rep_transport : forall W Σ (m m' : mem), sec_rep Σ m -> munch W m m' -> wmono bsegs m m' -> sec_avoid W Σ -> sec_rep Σ m'.
Proof.
ltac2:(KReplay.run1z (kr_t_RT_trans ()) [] "#+%Np%1p%2p%3p%4p%5p'2g0000S10g000PO1g001`g0034S11g003WS12g0045S13Q!s%1g004ZS14O1O1O1S15O1S16!s2%7O1S18O1S19g005?Q11Q12Q!sJ%:O1S1;O1pB1!tK$<Q1<g005aS1=f2f1O2g0074f4!s3$3g008Fg009XS1>f3f2!s9$:kf6f5!sQ$<BS1?Q1?g00<]S1@Q1>f5g00>1S1Ag00?NS1Bg00?nS1Cg00AAS1Dg00BTS1EQ18g00C:S1Fg00DMS1Gf!u;$O2!v,$E^S1HQ1CO1O3S1IO4Q1?Q!t2,F>S1JQ1BQ1CQ1DQ!sv'GYS1K!sn$2O1!sE5HoS1Lg00IOS1Mg00IoS1Ng00KDS1O!s]'!sa%!tJ'O3O4!tF-LUS1P!t#%g00N1S1Q!t+$:g00ODS1RO2S1S!sg/S1TO4S1UO2O2!u:1ObS1VQ1Pg00P?S1WQ!xB$2S1X!t/+P]S1Yg00R0S1ZQ!s%$g00ROS1[!xm'\!sS$;Q1S!s/7HQ1;!u=&3O2!td/]O4S1^!x,%RnS1_Q10Q19O1S1`Q1`!s?%SHS1aQ1>f6Q1FQ1Gf7!tC%bf0!wX$g00TYS1cg00U3S1dQ1LQ1MQ19f0O2S1eO1S1fQ1K!s^$3Q1cQ!{M$UQS1gQ19!sR$NQ1O!sF$2S1hf0!y|$V0S1i!sA$9!s+$!x-&VLf0O1O2i201spB0120S1j!sf'4O3O2O2i212w!sD%1!w93W^S1k!y-2Q1WQ!|s4Q17!w#'l!s/%!y/3S1mO4S1n!t/1Y9S1oQ!zn+?Q1_!wQ$;Q!w#&;O1S1pQ1p!s7$9!s%$!s/>!t#$;g00ZTS1q!u0'Qf5!{E,YQ!y1'!s%$\!t}'S1rf4O2!ud+f3!{y-f!|-/f1!s3/0!u\1sO3S1tO3S1uO3S1vO3S1wO3S1xO4i222w4!w1$!w?$32w3!s4$3O2i242w2!s4$4O2i252w1!s4$5O2i261j!s3$6O2i271b!s3$7!wu&_Q!zA'Q!yq$\1S1yQ1e!u_1!s%~!s%grO1S1z!yR+!w[+{!s93!s$CS1|!sKE!s$1S1}O3S1~Q!}s&g00\PS20f0O!wR$82bl!w8$8O2!z4<7g00]kS21Q1tO4i292gm!s[$9O2i2:2ga!s4$:O2!#511!|_/g00_HS22Q22Q13!s+&!s/+!s5+!sA34!uB-23O!ucA24!~0E!tG2!tP/!t-E5!~X226!#8b+Q25!#9^4_m!sX37O4O2O2S28!vM%!vO&!vR-A!u;4b!sk39!#;L/Q!#;G3!#6g&!#;B4Q1LQ1h!#:z8!#:8+^!}44!#8J/8!v+%:!#8J%Q1cQ1dQ!#8-$8!#8-+Q!#8%18O1O2S2;f0O3Q!#7|+j!sB'!#7]%!#7W/!#6T-Q1oQ!uq$!vZ,O2f3!sH,7!v[6!zU$!ua/4!sV0!vX78!vX<2;!#>T=7Q1PQ1T!xN%!t3,8!x@7!ve$9!ym$!tl<8!tl99!xF=!w/'9!#@NA8!tx,!t=,9Q1XQ1]O4S2<!xm9:!u-&;!xm%=!xm7;!xm=!vZ$S2>!xm7;!xm:!th'kQ1mO4S2?!s<0o!vv9:!vv<!#<t1!#<lQ?Q1qQ1xO!#;-'!#;$&!#:z&!#:t&!#:o&!#:j;!#76&:Q!#71&!#7'C;Q!#6~%!#6x&!#6r89Q24Q!#4E,9Q25Q!#3{+@!#3{79!|F7=!#3{2A!z[/9!z[9;!|I=>!zO>9!|I3!zAC<O1O1!z>7<!z>=<!z>%B!z>7<!z>9!z-4!u{$!vd,O2!#MY$f0!sK&:Q1AQ!vH1;!vH9<!vH=B!vH>;!}q7<!t19=!#30D=!#30A<!t='!t;,=!#3-+C!wk9>!wk&?!#3-$D!wn7?!wn=?!wn%E!wn7?!#3->=!#3-+F!s<0!#3-9>!#3-yC!#3-s>!#3-L?!#3-H=!#3-1=!#3-0G!#3-7=!#3-6D!#3-2H!yD2!zY7?!{d=E!zM5S2I!tw-!#312!zDB@!#31:@!zA=@O1O2!z>7@!#3-9!z-3!u{$!vd,!#3-3>Q1JQ!uL-?!|v5@!|v'!uU9A!uU&B!|s%J!uX7B!uX=B!uX;B!|p?@!|p'!s90!|m:A!|mzF!|mtA!|mMB!|mI@!|m2@!|m/!|j0@!x;&!#6R&K!x]9B!vs&C!x]%L!x]7C!x]=C!#6R$M!x`7C!x`?A!#6R+N!s<0!xc42J!xZvG!xZtB!xZMC!xZIA!xZ2A!#6I0OO!#6G4A!#6G6L!#6G2P!|v/A!#6G8C!#6G<M!#=n=A!#6D3!z6BD!#6D:D!z3=D!#3j:D!#6D9!yx3!ux$!v_'O2O2!#6>'C!#5s@E!u+&F!|<%Q!u/7F!u/=F!u/;F!|9?D!#5s4D!#5s;E!#5syJ!|?tE!|?MF!|?ID!|?2D!#5s4!xE9F!v[&G!xE%R!xE7G!xE=G!#5[$S!xH7G!xH?E!#5[+T!s<0!#5[4Q!xBvK!xBtF!xBMG!xBIE!xB2E!#5[0!#\I+!v\-!#5Y4R!#5Y2V!|\/E!#5Y8G!#5Y<S!#5Y=E!#ZM8E!#3`@!zA'H!#5f:H!z>=H!#3]:H!#5f9!z'3!v,$!vj%O!#5f'!tq4H!tq&I!tq;I!tq=I!tq;I!tq7!tI4I!tI&J!}W%W!tL7J!tL=J!tL;J!tL3!v7,I!}R,X!s<0!}R5W!}RvO!}RtJ!}RMK!}RII!}R2I!}R1Y!}R4I!#c9;K!#:U4S2Z!}[/I!}[9KO!#W2C!sI&!}g<I!}g9I!}gAJ!u0&L!zQ%[!zQ7L!zQ=L!zQ;L!zQ'S2\!}m2!zF3!v?$!w,%!s$%!#Os+!tw-KQ!tk&2\!uU&!s=$L!u6&M!~+$1!u30!#|Q&1O2S2]O1Q1K!sN$!uB:M!uB$1!uB5M!uB'!u/,M!|e,^!s<0!#@^9N!#@^yS!|ntN!|nMO!|nIM!|n2M!|n1_!|n4M!|n<O!zd%`!|q3a!|q/M!|q9O!|qEO!|qBM!|q9M!|qAN!u3&P!#9g:P!zR=P!#Br$b!|q7PO1O4S2c!#;`5!zR3!v?$!w0%!|q3!xc'`f3!|K84!v+%!tt72bf4O3Q!tP%!sa6!#x]%KfQ!uW=Q!}'$5!uT5Q!}'%!u?,Q!}%,d!s<0!}%:R!}%zW!}%tR!}%MS!}%IQ!}%2Q!}%1e!}%4Q!}%<S!#:q6f!|~/Q!|~9S!|~ES!|~BQ!|~9Q!|~AR!u0&T!|~;T!zM=T!|~%g!|~7T!|~%h!|~6!zO3!v?$!w,%!|~3!|117!|1'S!|l5gf8O3Q2h!{k/T!#SK4T!{h<U!{hzZ!{htU!{hMV!{hIT!{h2T!#SK2!sQ,U!#3_+i!s<0!vu:V!vuz[!vutV!vuMW!vuIU!vu2U!#3_0j!#3]1U!#3];W!#3]6k!{>/U!#3]8W!#3]DW!#3]AU!#3]8U!#3]@V!u0&X!#3]:X!#3]<XO!#GM9X!#R99!zG3!v9$2j!#3W+!#`y'W!~p5X!zy<Y!zyz^!zytY!zyMZ!zyIX!zy2X!~p1!sO,Y!v]<Z!v]z_!v]tZ!v]M[!v]IY!v]2Y!~X1l!u}'!va'!~V:[!~V7!z|0Y!~V9[!~VE[!~VBY!~V9Y!~VAZ!u0&\!#KB$n!~Y7\!~Y=\!~Y;\!#e%>Y!~45!zU$!vI$2l!~f6[!#Zq6n!zkvb!zkt]!zkM^!zkI\!zk2\!zk/!uzfc!uzt^!uzM_!uz?S2o!u},]!u}2]!u},S2p!u~'!sA&!}h;_!}h7q!zX/]!}h9_!}hE_!}hB]!}h9]!}hA^!u0&`!#=@:`!}e=`!}e;`!}e?]!}e5]!}e$!vF&2oQ2p!}k,!}m%!zAae!zAt`!zAMa!}=D!uP^f!uPta!uPMb!uP=!xJ,a!|f2a!|f/rQ!|f/a!|f<c!|f7s!yY/a!|f9c!|fEc!|fBa!|f9a!|fAb!u0&d!|f;d!|f=d!|f;d!|f?a!|f5a!|f$s!#:igg!z$tb!z$Mc!|R@2r!#35-!#V=+!ud^h!ud]!tD^i!tDY!w$<e!w$Mf!~&Ge!~&2e!~&/t!~&0e!~&<g!~&7u!zu/e!~&9g!~&Eg!~&Be!~&9e!~&Af!u0&h!~&;h!~&=h!~&;h!~&?e!~&5e!~&$u!~&hk!y~SS2v!{G,!z':f!z'Mg!~,At!~,5!~3,;Q2v!ujWl!uj$!yQ%Qf6O1Q1wO3!uyK!ul<i!ulMj!|qGi!|q2i!|q/w!|q0i!|q<k!|q7x!yd/i!|q9k!|qEk!|qBi!|q9i!|qAj!u0&l!|q;l!|q=l!|q;l!|q?i!|q5i!|q$x!|qho!#;usj!z$Mk!|nAw!|n?!u[On!|b08!|bL!vfT!t1'9!zZ,YQ1rf!sr$v!z>%!tCA!vu<m!vuMn!}wGm!}w2m!}w/y!}w0m!}w<o!}w7z!zj/m!}w9o!}wEo!}wBm!}w9m!}wAn!u0&p!}w;p!}w=p!}w;p!}w?m!}w5m!}w$z!}whs!}wtn!z$Mo!}wAy!}w?!uRFq!|c0;!|c27!|cF!t2Er!t20<!t22!us$!zb&f4O1Q1u!t?$!tA<!vt<q!vtMr!}vGq!}v2q!}v/{!}v0q!}v<s!}v7|!zi/q!}v9s!}vEs!}vBq!}v9q!}vAr!u0&t!}v;t!}v=t!}v;t!}v?q!}v5q!}v$|!}vhw!}vtr!z$Ms!}vA{!}vT!s|$t!|a0>!|a2:!|a/6!|a@!t0<u!t00?!t02;!t0/7!zd-!%7+$t!t=&!t?4!vp<u!vpMv!}rGu!}r2u!}r/}!}r0u!}r<w!}r7~!ze/u!}r9w!}rEw!}rBu!}r9u!}rAv!u0&x!}r;x!}r=x!}r;x!}r?u!}r5u!}r$~!}rh{!}rtv!z$Mw!}rA}!}rK!#44,!|_'A!|_2=!|_/!#FZ,D!%AA$!|_6!t-3x!t-0B!t-2>!t-/:!t-/6!s3/!zL$sO3S30!t@3!vo<y!voMz!}qGy!}q2y!}q-31!}q0y!}q<{!}q632!zd/y!}q9{!}qE{!}qBy!}q9y!}qAz!u0&|!}q;|!}q=|!}q;|!}q?y!}q5yQ1oQ!vF+!}q`p+01@!}ttz!z'M{!}t@31!}tB!zo&!|c/D!|c2@!|c/!#FV,D!#R_$!s3'4!|c+3!|c,!uX<|!uXM}!|]B!t,7}!t,M~!t,;!yF,}!}b2}!}b/!y[+!sA&!}b:!y?$!}e75!zX/}!}e8!sb'!}hA!sL-!}k<}!}k9}!}kA~!u9,A!}n:!sB'!}q9!sD'!}t7!sB'!}w<}!}w5}!}w$5!}wkD!}wt~!z>L!#3G$!}z@4!}z5!$hK2!tF&!ss&!tI7!sQ7!%&Z2!tr?C!|5Dp+01B!|81!s9&!|;,6!|;/!sD%!|>>D!|>77!xw-!sh&!|A:D!|AHD!|AA!t1&!|D6!s@&!|G>!vV%!uE+E!|J>E!|J@E!|J>E!|J>!tq&!|M2!s<&oQ!vj+!|PdH!|Ps!vY%!z]'S38!|VGD!|VA6O!#;R=`Q38!w^'yQ2]Q1}O3!tZ,DQ20!$g$$!tM=G!|1HF!|15F!|1/9!|13F!|1?H!|17:!x[2F!|1<H!|1HH!|1EF!|1<F!|1DG!uE,I!|1>I!|1@I!|1>I!|1BF!|18F!|1$:!|1kL!|1wG!#9^OH!|-A9!|-?!{}$1MQ19f3O2!|+2!tU$4!|+AJ!|+=!s[=!$vd9!wn0J!|_5J!|_/;!|_3J!|_?L!|_7<!y12J!|_<L!|_HL!|_EJ!|_<J!|_DK!uE,M!|_>M!|_@M!|_>M!|_BJ!|_8J!|_$<!|_kP!|_wK!|_PL!|_A;O!#C?7!sp7M!sp3!sJ6NQ21Q30!sJ'!vz0N!{k5N!{k/=!{k3N!{k?P!{k7>!x=2N!{k<P!{kHP!{kEN!{k<N!{kDO!uE,Q!{k>Q!{k@Q!{k>Q!{kBN!{k8N!{k$>!{kkT!{kwO!{kPP!{kA=!{k<!sg033!vG2Q!{85!$sp,!sQ0R!sQ'S3!s<1!sT%S3@!{d3R!{d?T!{d7A!tm2R!{d<T!{dHT!{dER!{d<R!{dDS!uE,U!{d>U!{d@U!{d>U!{dBR!{d8R!{d$A!{dkX!{dwS!{dPT!{d@1?Q3?Q3!%hC,O!$_>,!sf&!{M3!$o^'!&0j$aES3B!ud$g00bWS3CO2g00cmS3D!u{&!xY'WO1O1g00eGS3EQ1W!&8B$3F!x\&!$nz$3!{s3V!{s?X!{s7G!xE2V!{s<X!{sHX!{sEV!{s<V!{sDW!uE,Y!{s>Y!{s@Y!{s>Y!{sBV!{s8V!{s$G!{sk\!{swW!{sPX!{sC!ur-!{]4V!#8++!s$/p+01QQ!{h%ZQ3CO2Q!{^%[!xD,ZO1O1Q3EQ!{Q+Z!{Q%g00edS3H!tJ0Y!{V?[O1O1S3I!{Y3JO4S3K!sn3!{\:[!{\H!sL$S3L!{_5S3MO4S3N!t:0!{e%S3OO2S3P!vn2!$m~'S3Q!{n<Z!u],!$n/$3R!{q:\!{q@\!{q>!$n83S3SO2S3T!t}3!{w%S3U!s?3oQ!w3%V!{}i!$uVYS3WO2S3X!|'?!$u_2S3YO2S3Z!t]?!$uh9S3[O2S3\O2S3]O2S3^!v52!#@p'_!s<0!#@p&`O2S3aO2S3bO2S3cO2S3dO2S3eO2Q3HQ3KQ3Pg00f?S3f!se&\!u:$!w<&AQ3Jp+0!x3%Wp+01Vg00g^S3g!sR$!sH$!#\y$LQ1zO1S3hg00i3S3i!sG%3C!sJ%f1g00jHS3j!&=O$jb!yq$!t\$kg00kBS3l!s9%!sW%O4S3mQ3m!}e$kbS3nQ3kQ3mQ1B!s/$!sS+JQ1WQ16O1S3oO4S3p!sH4PQ!&Gh&4S3q!sE4XQ1W!&9Q+S3rO4S3s!sM4k!tc&t!s@4o!s@&u!s@4q!&9f/!&9W%!&:`,O1S3vO4S3w!sa320!sa$lO1S3xO4S3y!sH41Q!ug%z!s@44!t_&{!s@45!s@&|Q1HQ3kO1S3}O3S3~O3S40O3S41O3S42O3S43O3S44O3S45O3S46O3S47O3S48!wZ$l9S49!wZ%O2O3O6g00lS!#[Z/GO2S4:Q1}O3S4;!#3U&LQ4:O1S4<!uX$7O1S4=O3S4>g00m:S4?!sg$d!sp%O1!yq$cQ1dO1!s?$yg00m_!ss+!&Ex$!&It$!#4K$yf1f!&JJ$n<!s1$2O3i2;1y!|c$;i2<1x!s1$<Q4:Q4<Q49Q1dQ4<O2Q1}Q4=!s7'=O2S4@O<fCO4S4AQ!tp$n_S4B!uV&HO2S4CO1S4Dg00oDS4EQ1R!uX$CO1O2S4FQ!sS'p+01AO2S4GO1S4HQ!sQ,!%cL$4I!uF$Hg00o`S4JO1Q10Q4JO1g010LQ1df!sM$Kg010jS4L!v0$g011HS4Mg011lS4N!s;'2WS4Og0136S4PQ4Pg013VS4Qg0146S4RQ1dg014a!tB$4O2S4Sg015DS4TQ4SO4g015kS4UO7g016KQ!t$&Q4QO2S4Vg016mf0f2Q49g017_S4Wg018?S4XO2Q1cQ!s6%_f0f2O2Q4XO3dg019K!t?$Rf1O3O4S4Yi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!&JL$@S4Z!wn$Ef0f0O2pB1!s;$[f0Q1AO1i2A7__arith!sd$Ai2B5cstr0!s5$Bi2C4cstr!s4$Ci2D3Lb!sA%Dg019jS4\!wl$VQ1AQ3hO2S4]!s4'FO2S4^O2Q4EQ4^Q!s1%?!|t&4EQ1df0!yz'E!s=%g01:UQ4E!zQ&!u:%;!sK%S4_Q4]Q4^g01;3S4`!sp&!s%0V!s|/!s1:V!tQ'9!t@%;YS!xS&dg01<<S4bQ1V!tQ&4O2i2E1!&I1$Ei2F1n!s1$FS4cQ1AQ1A!{p&1AO2Q3hQ3Fg01<`S4d!}Y'!s%%L!s%$!t`9y!sj'!&TO%!ug'eQ1zQ3F!sD&!vo%fO<S4gOB!vq%!}='^O2O<Q!}6$Q4DQ4FQ4HQ!|='Q!|8/Q4KQ!|#&Q4M!zs,OQ!{k$Q4QQ!{a'=ES4h!t,$Sg01=hS4i!tV,jO3S4kQ4TQ4kO4Q4UO7Q4VQ4Y!ze%!zY%!zP%!zH'lQ!xg&Vf0!sl&mQ4m!zT,n!zT&!zI%!z@%!z8%!z1%O4O8!#FB%\!#<?$g01>KS4oQ3!%eT$4pO3eO:Q3HQ3NQ3OQ!#=J8JQ3Mp+0!#OC%p+01VQ!#=E'JQ3oQ1J!wv${O1S4qQ!#=@-JQ3of1g01?bS4rQ1c!#<b%3pO3Q!#<p%pQ48O3Q3j!sE'p!sE37O3Q!#8i%pO2O3O3O6!x-64ZQ!}b%J!v4=Q!}:,JQ4qO2S4s!s4&3oO2S4t!}:&tQ!s1%!}:<4_Q4s!sN$!|k^4c!v[$J!{:'JO2Q4qQ3oQ!{yN4eQ1{!sZ$!{a%oO2O<S4uOB!u=%!{^'t!{^tQ!{Y'Q!{T&oO2O3S4v!{Q$v!{QJwQ!{Q/!wL$xQ4x!{Q,y!xCB!{Q1!zK$4oQ3MO1O1!{I&!{@8PQ1Tp+01J!{@7!#Ck'!s1$LQ1ZQ!#Nu%4z!{J0!sO+f1Q!{J0q!{',q!{J%!sE,p!sE37!{i0q!sE36!{i,q!{i&!{kBP!{kHPQ4zO2S4{Q1X!{`%1X!s1&!{`@{Q1X!{`dP!tN$!{`%PO2Q4z!w:+!{eR!wb%!sd,!sz%!&i]&O<O!$/i$X!s@'XO2S4|!{t~!tN13S4}!{y$}!{yHQ!{v-!sk+S4~Q4~!{{'!xPBS50!{{1P!{{&!#hE%3eO:O4O4Q3HQ3QQ3e!|0:XQ1]p+01F!|07XQ3r!sI$LQ1\O1S51!{~0XQ3r!{y3s!{;,s!{y6!sE17!sE0q!sE36!|@0s!sE35!|@,s!|@+3O6Q50!{f-XQ51O2S52!s4&3rO2S53!{q%53Q!s1%!{q?52Q53!{qd!z[%|Q51Q3r!{dS\!sZ$!#8K$r!{U&!u2$!s;&53!#8H{}!#8H&r!{M$54Q4TQ54!{MQQ4~!w?&5Q55!{IJ!{F1X!{F']!#8C,HQ3TQ3dg01@<S56Q1`Q3Sf~Q3H!#YT+YQ3If~!#]5/!#^~$9f~O2O1S57!#_U,3S58Q!#]G-3Lf~!#]87[!#]8$S59O2g01@VS5:!|p63If~fz!|l,g01B1S5;!tW$!tE'!w#$!u`$]Q3R!#b`$!#Q=&G1z!vl$Gf0Q57fvO6!up%58Q59fvfuO4!~G+UQ3c!~G:kQ1mfqp!~D6kQ3F!s+$h!~<0kQ3F!~<3t!}7,t!~<6!sE1!~<4!sE16!sE0s!sE35!~[0t!sE34!~[,t!~[-!#;yAk!#;yGk!#Nz$5<!s4'FO2S5=!#39%=Q!s1%!#39?<Q5=!#39ckQ1k!#:n&k!#Mf&Q4gOB!tT%!~['=!~[:4lQ!#Jc$k!|sKk!|s'm!|s1VQ3b!yn:oQ3Jfm!yn7o!yn$o!yn3o!yn6u!xJ,u!yn6!sE1!yn4!sE1!yn4!sE15!sE0t!sE34!z50u!sE33!z5,u!z50!z7Bo!z7Ho!z7&>!s4'!z7$?!z7&?Q!s1%!z7@>Q5?!z7doQ1!#K2&1o!z72?!t/$!z7%?!z7Co!z7KoQ!#Qb-^Q3a!s/$XQ3]Q56Q1;Q3Wfc!s1$!#l%T^!$\F/hO!%99Pf_!tE$!t<L]!t<0gO!$]\0cO!%/`Jf[!tF@!#wU0!t='f!t=2bO!$^s,^O!$~-DfW!tD7!#n4+!t;/e!t;2a!t;/]!sC,DfYO1Q!$tV<fS!tB-!t9'Z!t90d!t92`!t9/\!t9/X!s3/TO!$aC$!tH3f!#XY:!tA-c!tA2_!tA/[!t4/W!s3/S!s3/OO!$#o0!s$&S5@fN!#616qQ3v!tS$LQ1|O1S5A!#69/qQ3v!#692w!#4N+w!#695!sE1!#693!sE1!#693!sE1!#693!sE14!sE0u!sE33!#6X/w!sE32!#6X+w!#6X1!#6ZAq!#6ZGqQ5AO2S5B!s4&3vO2S5C!#6Z%CQ!s1%!#6Z?BQ5C!#6ZcqQ1q!#6Z&qO2Q5AQ3v!#J-R|!sZ$!#J-$v!#J-&C!tm$!#7@$C!#[P~!#[P$v!#J-$DQ4TQ5D!#RUS!wF%EQ5E!#J,-q!#9#Jq!#@8%5@!#RM/!s$'Q3HQ3ZQ3\Q!#J4%YfGQ3HQ4;!#J7-20fGO4fCQ!#I0720fGfB!}]-5;!wk$}Q1y!#H|'20!$+^&!#h|%O!'9k$F!~3+20Q3x!sN/Q1}O1S5FO2S5G!~>/!sP$!~>3y!|4,y!~>6!sE1!~>4!sE1!~>4!sE1!~>4!sE1!~>4!sE13!sE0w!sE32!~]0y!sE31!~],y!~]4!~_A20!~_G20Q5GO2S5H!s4&3xO2S5I!#^R%V!wh,4=O2S5JO2S5KQ!sG%!~u@HQ5K!~uc20Q20!}s&20O2Q5GQ5J!s|93E!s|E3!#sI%!sy&!#r0&Q4bQ3E!#r'+!sT$E!zo'!s%$4fQ5FQ4=!#4AR!#{M$@O<OBOBQ5IQ5I!#4;&I!#4;|g01BO!s1$j!#4F%4=!yU%Q4T!#4a3x!sA$!#4XR5JO2!#4b%x!$3V$!#4\%!z7?O4O8Q4:fCO6!#_o%!#@q$3[f>!#@|72!#>u,?!#@E&!$1T%f!#iV9!sZ/!%9M,!%,J%!$7n,5Lf9p!#?V421Q3oQ21Q!#r30!s=$!#462z!}e,z!#465!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE1!#463!sE12!sE0y!sE31!#4U/z!sE30!#4U+z!#4U5!#4WA1!#4WG1!#te$5M!s4&3oO2S5N!#@8%NQ!s1%!#4A?MQ5N!#4Ac1!tY$!#4A$1!#te+uOB!tT%!~='N!#Ol:wQ4y!umB!#=k/21!#=k&L!#=k3Q3HQ3_Q3`!{p:4Q26f5!{J74Q3F!s+$!#W,/!s=$!{J3{!xZ,{!{J6!sE1!{J4!sE1!{J4!sE1!{J4!sE1!{J4!sE1!{J4!sE1!{J4!sE11!sE0z!sE30!{i0{!sE23~!{i,{!{i8!{k9!#881g01C2S5O!#8/%!#8BGi!zI$4O2S5PQ4TQ5P!#7rAQ4!&mj$4O2f0!}0F4!#Yv%Q!s4'FO2S5R!}0&RQ5RO2S5S!}3BQQ5R!}3d4Q24!}3'4!#Yy1R!t/$!}3%R!#<J:!#<G1!w0Qh!t&$PQ4jO3S5T!w3$T!w3C5S!w'=!~F14!~F&26!#}WA25Q27f4!~575!~5$5!~535!~56|!z~,|!~56!sE1!~54!sE1!~54!sE1!~54!sE1!~54!sE1!~54!sE1!~54!sE1!~54!sE10!sE0{!sE2!~5$!~T,|!sE3}!~T,|!~T:!~VHQ!~QW5O2S5U!zD$U!~QG5!sY$!~QH5!~Q&V!s4'!~Q$W!~Q&WQ5WO2S5X!~QBVQ5W!~Qd5Q25!~Q'5!~Q2W!t/$!~Q%W!~Q~U!~Q&Y!w3$Y!~QDX!~QK5!~Q'7!#T^7O4i2H2DP!v0$Hi2I2DJ!s2$I!#Ks$n200100001012!s/$00i2J2N!#L1$Ji2K2N!$@o$K!sX'11!sX5L1H!sK$Li2M2J!#TY$M!s+$9!t7712<00!wm%L!s+$:!sL+1!sL9i2N2J!tc%Ni2O2L!'gt$O!tc+!u=4!t+-8!t+C!uQ=!tL'P2J!u}%!vi%2!sxC!s+$3!sLH4!sLH5!sLH6!sLH7!v-c!vNEQ1R!s1$Q!t97!sQ1R2PG!s2$R!sRES1F!s1$Si2T1!uC%T!s\EU1U!s1$U!sQC!s+$1!yDeV1!y=%V!sQEW2C!|=%Wi2X2C!{I%X!tQ+!{=:i2Y2C!zO%Y!uKC!tR=Q1=f6f4O2ei2Z2HD!sV$Zi2[2W!}s%[i2\2M!v[%\i2]2HS!s2$]i2^2m'!s2$^!s+$Ei2_2Σ!s2$_i2`1W!s1$`o").
Qed.

Definition quar_avoid (W : list ivl) (Σ : rtsA) : Prop :=
  disjoint_from W (qcacheT (l_T (lay Σ))) 32 /\ dsjl W [(i_q_global, 32); (i_q_cmutex, 4)]
  /\ Forall (fun b => disjoint_from W (fst b) 8192) (ql Σ ++ qg Σ).

Lemma qchain_transport : forall W (m m' : mem) bs, qchain m bs -> munch W m m' -> wmono bsegs m m' ->
  Forall (fun b => disjoint_from W (fst b) 8192) bs -> qchain m' bs.
Proof.
  intros W m m' bs. induction bs as [|[b ents] bs IH]; intros H MU WM A; [exact I|].
  apply Forall_cons_iff in A as [A1 A2]. cbn [fst] in A1. destruct H as [(H1 & (ws & U & Hl & Hf) & Hn) H2].
  split; [|exact (IH H2 MU WM A2)]. split; [apply (rw_cells_transport bsegs W m m' _ _ H1 MU WM); cs_size; eapply dsj_sub; [exact A1| |]; lia|].
  split; [|exact Hn]. exists ws. split; [|split; [exact Hl | exact Hf]]. apply (u64arr_transport bsegs W m m' _ _ U MU WM).
  rewrite Hl. eapply dsj_sub; [exact A1| |]; lia.
Qed.

Lemma quar_rep_transport : forall W Σ (m m' : mem), quar_rep Σ m -> munch W m m' -> wmono bsegs m m' -> quar_avoid W Σ -> quar_rep Σ m'.
Proof.
  intros W Σ m m' ((Q1 & C1) & (Q2 & C2) & X) MU WM (A1 & A2 & A3). apply Forall_app in A3 as [A3 A4].
  split; [split; [apply (rw_cells_transport bsegs W m m' _ _ Q1 MU WM); cs_size; exact A1 | exact (qchain_transport W m m' _ C1 MU WM A3)]|].
  split; [split; [rwc_lit A2 | exact (qchain_transport W m m' _ C2 MU WM A4)]|]. rwc_lit A2.
Qed.

Definition dep_avoid (W : list ivl) (L : layoutA) : Prop :=
  dsjl W [(0x1b3c58, 0x5b3c58 + 4 - 0x1b3c58); (0x5b3c68, 8); (0x1a3c48, 8); (0x1a3c58, 0x1a3c60 + 4 - 0x1a3c58)]
  /\ disjoint_from W (l_DNB L) (2 ^ 20) /\ disjoint_from W (l_SSB L) (2 ^ 23).

Lemma dep_rep_transport : forall W L d (m m' : mem), dep_rep L d m -> depot_ok d (l_DNB L) (l_SSB L) (l_ACEIL L) ->
  munch W m m' -> wmono bsegs m m' -> dep_avoid W L -> dep_rep L d m'.
Proof.
intros W L d m m' HR HOK MU WM HD. unfold dep_rep in *. destruct HD as (DJ & DD & DS).
apply (depot_rep_frame d _ (l_DNB L) (l_SSB L) (l_ACEIL L) W m m' HR HOK MU WM).
- apply (dsjl_in W _ _ _ DJ). in_lit.
- apply (dsjl_in W _ _ _ DJ). in_lit.
- exact DD.
- apply (dsjl_in W _ _ _ DJ). in_lit.
- apply (dsjl_in W _ _ _ DJ). in_lit.
- exact DS.
Qed.

Definition fs_lits : list (Z * Z) :=
  [(tpA, 8); (0xd2a58, 1); (g_real_tls_get_addr, 8); (g_dtv_ptr, 8); (g_dtv1, 8); (g_got_common_flags, 8);
   (g_intercept_tls_get_addr, 1); (g_got_verbosity, 8); (g_current_verbosity, 4); (g_tls_index, 16); (g_got_dtls_off, 8);
   (g_tls_dtls, 8)].
Definition fs_cls_avoid (W : list ivl) (FSB c : Z) (f : fsst) : Prop :=
  disjoint_from W (FSB + 8 * c) 8 /\ disjoint_from W (fl_base FSB c) (Z.of_nat (length (fss_flags f)))
  /\ (forall p, 0 <= p < NF c -> nth (Z.to_nat p) (fss_flags f) 1 = 0 ->
        disjoint_from W (frame_addr FSB c p) (fsz c) /\ disjoint_from W (shad (frame_addr FSB c p)) (fsz c / 8)).
Definition fs_avoid (W : list ivl) (Σ : rtsA) : Prop :=
  let L := lay Σ in
  disjoint_from W (l_FSB L + 0x58) 9 /\ fs_cls_avoid W (l_FSB L) 0 (fs0 Σ) /\ fs_cls_avoid W (l_FSB L) 2 (fs2 Σ)
  /\ fs_cls_avoid W (l_FSB L) 1 (fs4 Σ) /\ dsjl W fs_lits /\ disjoint_from W (l_DTV L + 24) 8 /\ disjoint_from W (l_T L + 48) 16
  /\ Forall (fun fk => disjoint_from W (fst fk + fs_size (snd fk) - 8) 8) (frames Σ).

Lemma fs_cls_rep_transport : forall W FSB c f (m m' : mem), fs_cls_rep FSB c f m -> munch W m m' -> wmono bsegs m m' ->
  fs_cls_avoid W FSB c f -> fs_cls_rep FSB c f m'.
Proof.
  intros W FSB c f m m' (H1 & H2 & H3) MU WM (A1 & A2 & A3). unfold fs_hint, fs_flags in *.
  split; [apply (rw_cells_transport bsegs W m m' _ _ H1 MU WM); cs_size; exact A1|].
  split; [apply (u8arr_transport bsegs W m m' _ _ H2 MU WM); rewrite length_map; exact A2|].
  exact (fs_free_frames_transport FSB c m m' _ W H3 MU WM A3).
Qed.

Lemma fs_rep_transport : forall W Σ (m m' : mem), fs_rep Σ m -> munch W m m' -> wmono bsegs m m' -> fs_avoid W Σ -> fs_rep Σ m'.
Proof.
intros W Σ m m' HF MU WM HD. unfold fs_rep, fs_avoid in *. cbv zeta in HF, HD |- *.
destruct HF as (FC & F0 & F2 & F4 & TP & (dtvbeg & Hdb & TG) & (tb & te & TT) & FB).
destruct HD as (D1 & D0 & D2 & D4 & DL & DD & DT & DF).
refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
- unfold fs_const in *. eapply rw_cells_transport; [exact FC | exact MU | exact WM |]. cs_size. exact D1.
- exact (fs_cls_rep_transport W _ 0 _ m m' F0 MU WM D0).
- exact (fs_cls_rep_transport W _ 2 _ m m' F2 MU WM D2).
- exact (fs_cls_rep_transport W _ 1 _ m m' F4 MU WM D4).
- rwc_lit DL.
- exists dtvbeg. split; [exact Hdb|]. unfold tga_cells, dtls_cells in *.
  destruct TG as (T1 & T2 & T3 & T4 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + rwc_lit DL.
  + eapply rw_cells_transport; [exact G8 | exact MU | exact WM |]. cs_size. exact DD.
- exists tb, te. unfold ttls_cells in *. eapply rw_cells_transport; [exact TT | exact MU | exact WM |]. cs_size. exact DT.
- unfold fs_busy in *. apply Forall_forall. intros [f k] Hin. cbn [fst snd].
  destruct (proj1 (Forall_forall _ _) FB (f, k) Hin) as (p & Hp & W1 & W2 & C). cbn [fst snd] in *.
  pose proof (proj1 (Forall_forall _ _) DF (f, k) Hin) as D. cbn [fst snd] in D.
  exists p. split; [exact Hp|]. split; [exact (wr_at_wmono m m' _ _ W1 WM)|]. split; [exact (wr_at_wmono m m' _ _ W2 WM)|].
  eapply rw_cells_transport; [exact C | exact MU | exact WM |]. cs_size. exact D.
Qed.

Definition ia_lits : list (Z * Z) :=
  [(g_ia_word, 4); (IAP, 1); (IAP + 8, 0x40000); (IAP + 0x40040, 0xd80); (IAP + 0x40dc0, 0x40248); (IAP + 0x81008, 40);
   (0xc8a50, 8); (0x161820, 8)].

Section IA_T.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
Lemma ia_rep_transport : forall W Σ (m m' : mem), ia_rep Σ m -> munch W m m' -> wmono bsegs m m' -> dsjl W ia_lits -> ia_rep Σ m'.
Proof.
Ltac in_ia := unfold ia_lits; simpl; repeat (first [left; reflexivity | right]).
  intros W Σ m m' [b IS] MU WM DJ. exists b.
  assert (AG : forall a n, In (a, n) ia_lits -> 0 <= a -> a + n <= 2 ^ 64 -> agree_iv a (a + n) m m').
  { intros a n H H1 H2. apply (agree_iv_of_munch W m m' a n MU H1 H2). exact (dsjl_in W ia_lits a n DJ H). }
  assert (L1 : Z.of_nat (length (repeat (Z_to_bv 8 0) (Z.to_nat 0x40000))) = 0x40000) by (rewrite repeat_length; lia).
  destruct b; unfold ia_state in *.
  - destruct IS as [R U]. split.
    + eapply rw_cells_agree; [exact R|]. apply (AG g_ia_word 4); [in_ia | unfold g_ia_word; lia | unfold g_ia_word; lia].
    + eapply u8arr_agree; [exact U|]. rewrite L1. apply (AG (IAP + 8) 0x40000); [in_ia | unfold IAP; lia | unfold IAP; lia].
  - destruct IS as (R0 & (j1 & P1) & (bs2 & L2 & U2) & (bs3 & L3 & U3) & (bs4 & L4 & U4) & (j5 & P5) & R6 & R7).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    + eapply rw_cells_agree; [exact R0|]. apply (AG g_ia_word 4); [in_ia | unfold g_ia_word; lia | unfold g_ia_word; lia].
    + exists j1. eapply rw_cells_agree; [exact P1|]. apply (AG IAP 1); [in_ia | unfold IAP; lia | unfold IAP; lia].
    + exists bs2. split; [exact L2|]. eapply u8arr_agree; [exact U2|]. rewrite L2. apply (AG (IAP + 8) 0x40000); [in_ia | unfold IAP; lia | unfold IAP; lia].
    + exists bs3. split; [exact L3|]. eapply u8arr_agree; [exact U3|]. rewrite L3. apply (AG (IAP + 0x40040) 0xd80); [in_ia | unfold IAP; lia | unfold IAP; lia].
    + exists bs4. split; [exact L4|]. eapply u8arr_agree; [exact U4|]. rewrite L4. apply (AG (IAP + 0x40dc0) 0x40248); [in_ia | unfold IAP; lia | unfold IAP; lia].
    + exists j5. eapply rw_cells_agree; [exact P5|]. apply (AG (IAP + 0x81008) 40); [in_ia | unfold IAP; lia | unfold IAP; lia].
    + eapply rw_cells_agree; [exact R6|]. apply (AG 0xc8a50 8); [in_ia | lia | lia].
    + eapply rw_cells_agree; [exact R7|]. apply (AG 0x161820 8); [in_ia | lia | lia].
Qed.
End IA_T.

Definition shadow_avoid (W : list ivl) (L : layoutA) : Prop :=
  disjoint_from W (shad (l_ACEIL L)) (Z.max 0 ((2 ^ 47 - l_ACEIL L) / 8))

  /\ Forall (fun r => disjoint_from W (shad (fst r)) (shad (snd r - 1) + 1 - shad (fst r))) CS_ACC.

Lemma acc_transport : forall W (m m' : mem) a n, acc bsegs m a n -> munch W m m' -> 0 < n ->
  disjoint_from W (shad a) (shad (a + n - 1) + 1 - shad a) -> acc bsegs m' a n.
Proof.
  intros W m m' a n H MU Hn D i Hi. destruct (H i Hi) as (b & Hb & Ho). exists b. split; [|exact Ho].
  apply (bytes_at_transport bsegs W m m' _ _ Hb MU). cbn [length Z.of_nat].
  apply (dsj_sub W (shad a) _ _ _ D); unfold shad; [apply Z.add_le_mono_r; apply Z.div_le_mono; lia|].
  assert ((a + i) / 8 <= (a + n - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

Lemma shadow_rep_transport : forall W L (m m' : mem), shadow_rep L m -> munch W m m' -> wmono bsegs m m' -> shadow_avoid W L -> shadow_rep L m'.
Proof.
  intros W L m m' ((BC & B) & S1 & S2 & SA) MU WM (A & AS). split; [|split; [exact (stk_wmono m m' _ _ S1 WM) | split; [exact (stk_wmono m m' _ _ S2 WM)|]]].
  - split; [exact BC|]. apply (bytes_at_transport bsegs W m m' _ _ B MU). rewrite length_app. unfold zrun. rewrite repeat_length.
    replace (Z.of_nat (Z.to_nat ((l_ceil L - l_ACEIL L) / 8) + length (l_vsh L))) with (Z.max 0 ((2 ^ 47 - l_ACEIL L) / 8))
      by (unfold l_ceil in *; rewrite Nat2Z.inj_add; Z.div_mod_to_equations; lia). exact A.
  - unfold static_acc in *. apply Forall_forall. intros r Hr. pose proof (proj1 (Forall_forall _ _) SA r Hr) as X.
    pose proof (proj1 (Forall_forall _ _) AS r Hr) as D. cbv beta in X, D.
    destruct (Z_lt_le_dec 0 (snd r - fst r)) as [Hlh|Hle]; [|unfold acc; intros i Hi; exfalso; lia].
    assert (Hd : disjoint_from W (shad (fst r)) (shad (fst r + (snd r - fst r) - 1) + 1 - shad (fst r))) by (replace (fst r + (snd r - fst r) - 1) with (snd r - 1) by lia; exact D).
    exact (acc_transport W m m' _ _ X MU Hlh Hd).
Qed.

Definition consts_avoid (W : list ivl) (L : layoutA) : Prop := Forall (fun r => disjoint_from W (fst r) (snd r - fst r)) (consts_rngs L).

Lemma consts_rep_transport : forall W L (m m' : mem), consts_rep L m -> munch W m m' -> wmono bsegs m m' -> consts_avoid W L -> consts_rep L m'.
Proof.
intros W L m m' H MU WM HD. apply (consts_rep_frame L m m' H); [|exact WM].
intros a Ha. unfold in_rngs in Ha. apply Exists_exists in Ha as (r & Hr & Hx). cbv beta in Hx.
apply MU. apply (disjoint_outside W (fst r) (snd r - fst r)); [exact (proj1 (Forall_forall _ _) HD r Hr) | lia].
Qed.

Definition art_avoid (W : list ivl) (Σ : rtsA) : Prop :=
  consts_avoid W (lay Σ)
  /\ (forall c, 1 <= c <= 31 -> reg_avoid W (l_SB (lay Σ)) c (pr Σ c) /\ pclass_avoid W (l_T (lay Σ)) c)
  /\ (forall c i st, 1 <= c <= 31 -> nth_error (r_st (pr Σ c)) i = Some st -> pchunk_avoid W (l_SB (lay Σ)) c i st)
  /\ (forall k s, nth_error (sec Σ) k = Some s -> schunk_avoid W s)
  /\ sec_avoid W Σ /\ quar_avoid W Σ /\ dep_avoid W (lay Σ) /\ fs_avoid W Σ /\ dsjl W ia_lits /\ shadow_avoid W (lay Σ).

Lemma ART_transport : forall W Σ (m m' : mem), ART_A Σ m -> munch W m m' -> wmono bsegs m m' -> art_avoid W Σ -> ART_A Σ m'.
Proof.
intros W Σ m m' HA MU WM HV. pose proof HA as HA0.
destruct HA as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12).
pose proof H1 as HW. destruct HW as (_ & _ & _ & _ & _ & _ & _ & HDo & _).
destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10).
refine (conj H1 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
- exact (consts_rep_transport W (lay Σ) m m' H2 MU WM V1).
- intros c Hc. exact (reg_rep_transport W _ c _ m m' (H3 c Hc) MU WM (proj1 (V2 c Hc))).
- intros c Hc. exact (pclass_rep_transport W _ c _ _ m m' (H4 c Hc) MU WM (proj2 (V2 c Hc))).
- destruct H5 as (C1 & C2). split.
  + intros c i st Hc Hn. exact (pchunk_transport W _ c i st m m' (C1 c i st Hc Hn) MU WM (V3 c i st Hc Hn)).
  + intros k s Hk. exact (schunk_transport W k s m m' (C2 k s Hk) MU WM (V4 k s Hk)).
- exact (sec_rep_transport W Σ m m' H6 MU WM V5).
- exact (quar_rep_transport W Σ m m' H7 MU WM V6).
- exact (dep_rep_transport W (lay Σ) (dep Σ) m m' H8 HDo MU WM V7).
- exact (fs_rep_transport W Σ m m' H9 MU WM V8).
- exact (ia_rep_transport W Σ m m' H10 MU WM V9).
- exact (shadow_rep_transport W (lay Σ) m m' H11 MU WM V10).
- exact (vis_rep_wmono (rtA_allow Σ) m m' H12 WM).
Qed.
