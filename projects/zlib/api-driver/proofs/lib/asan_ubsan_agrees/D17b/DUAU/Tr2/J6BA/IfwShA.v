(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template               (md5         ) with the patch list                         (1 patches). What changes: `fr_f : amem_rng sp 240` -> 272 (inflate_fast's frame). Nothing else. *)
(*         (ASan back-mode inflate_fast,           ): J6A/IfShA's Tables section over J6BA/IfwCtxA.iff_pre_wA, at
   any fixed tables (their codes from the record's ifp_lfx / ifp_dfx), and the footprint of the two code tables the
   loop reads (lencode / distcode: an rng over the table and over its shadow, inside the state's codes area or a
   fixed table). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** J6A/IfShA.ffshA with the window's shadow asked only for a non-empty window (the same name and projections, so
    the J6A walks' texts read it unchanged): in back mode the walk runs at WB = P0 with the window emptied, and the
    output's shadow need not have shz's shape at length 0 *)
Record ffshA (segs : list Segment) (mem : word -> option byte) (sp ZP S I0 P0 WB IN ON WN LFX DFX : Z) : Prop := FFSH {
  fs_Z : shz0 segs mem ZP 112; fs_S : shz0 segs mem S 7176;
  fs_I : shz segs mem I0 IN; fs_P : shz segs mem P0 ON; fs_W : 0 < WN -> shz segs mem WB WN;
  fs_L : shz0 segs mem LFX 2048; fs_D : shz0 segs mem DFX 128;
  fr_f : amem_rng sp 272; fr_Z : amem_rng ZP 112; fr_S : amem_rng S 7176;
  fr_I : amem_rng I0 IN; fr_P : amem_rng P0 ON; fr_W : amem_rng WB WN;
  fr_L : amem_rng LFX 2048; fr_D : amem_rng DFX 128 }.

Lemma memi_shf : forall segs mem sp ZP S I0 P0 WB IN ON WN LFX DFX SV m ob,
  ffshA segs mem sp ZP S I0 P0 WB IN ON WN LFX DFX ->
  MEMINV segs mem sp ON ZP S P0 SV m ob ->
  shz0 segs m ZP 112 /\ shz0 segs m S 7176 /\ (0 < IN -> shz segs m I0 IN) /\ (0 < ON -> shz segs m P0 ON)
  /\ (0 < WN -> shz segs m WB WN) /\ shz0 segs m LFX 2048 /\ shz0 segs m DFX 128.
Proof.
  intros segs mem sp ZP S I0 P0 WB IN ON WN LFX DFX SV m ob A HM.
  destruct A as [Z1 Z2 Z3 Z4 Z5 Z6 Z7 R1 R2 R3 R4 R5 R6 R7 R8].
  split; [exact (memi_shz0 R1 R5 SV m ob ZP 112 HM R2 ltac:(lia) Z1)|].
  split; [exact (memi_shz0 R1 R5 SV m ob S 7176 HM R3 ltac:(lia) Z2)|].
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob I0 IN HM R4 Hn Z3)|].
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob P0 ON HM R5 Hn Z4)|].
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob WB WN HM R6 Hn (Z5 Hn))|].
  split; [exact (memi_shz0 R1 R5 SV m ob LFX 2048 HM R7 ltac:(lia) Z6)|].
  exact (memi_shz0 R1 R5 SV m ob DFX 128 HM R8 ltac:(lia) Z7).
Qed.

Section Tables.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {segs : list Segment} {LFX DFX RLO RHI WLO : Z}
        {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_pre_wA RNG segs LFX DFX RLO RHI WLO mem sp ra s c r ZP S I0 P0 WB.
Local Notation LC := (codeptr_addr LFX DFX S (is_lencode s)).
Local Notation DC := (codeptr_addr LFX DFX S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation LF1 := (FF1 sp P0 (arr_len (ic_outbuf c))).
Local Notation FI := (FINV mem sp P0 (arr_len (ic_outbuf c)) ZP S).

Lemma lencode_cellsA : forall m, FI LF1 m -> cells segs m LC 4 4 LCN (code_at s (is_lencode s)).
Proof.
  intros m HM. pose proof (ifp_r_lencode C) as Hr.
  destruct (is_lencode s) as [ofs| |] eqn:E.
  - apply (FINV1_ctab_dyn C m ofs HM). exact Hr.
  - cbn [codeptr_addr ctab_len code_at]. exact (ifp_lfx C m (FINV1_rod C m HM)).
  - cbn [codeptr_addr ctab_len code_at]. exact (ifp_dfx C m (FINV1_rod C m HM)).
Qed.

Lemma distcode_cellsA : forall m, FI LF1 m -> cells segs m DC 4 4 DCN (code_at s (is_distcode s)).
Proof.
  intros m HM. pose proof (ifp_r_distcode C) as Hr.
  destruct (is_distcode s) as [ofs| |] eqn:E.
  - apply (FINV1_ctab_dyn C m ofs HM). exact Hr.
  - cbn [codeptr_addr ctab_len code_at]. exact (ifp_lfx C m (FINV1_rod C m HM)).
  - cbn [codeptr_addr ctab_len code_at]. exact (ifp_dfx C m (FINV1_rod C m HM)).
Qed.

(** the code tables' footprint *)
Lemma ctab_rng : forall cp, match cp with CDyn ofs => 0 <= ofs <= 1444 | _ => True end ->
  rng RNG (codeptr_addr LFX DFX S cp) (4 * ctab_len cp).
Proof.
  intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *.
  - apply (rng_sub RNG S 7176); [exact (ifp_rgS C) | lia | lia].
  - apply (rng_sub RNG LFX 2048); [exact (ifp_rgL C) | lia | lia].
  - apply (rng_sub RNG DFX 128); [exact (ifp_rgD C) | lia | lia].
Qed.

Lemma ctab_rsh : forall cp, match cp with CDyn ofs => 0 <= ofs <= 1444 | _ => True end ->
  fpsh RNG (codeptr_addr LFX DFX S cp) (4 * ctab_len cp).
Proof.
  intros cp Hr. pose proof (ifp_S C) as HS.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *.
  - apply (fpsh_sub RNG S 7176); [exact (ifp_rsS C) | lia | lia | lia].
  - apply (fpsh_sub RNG LFX 2048); [exact (ifp_rsL C) | lia | lia | lia].
  - apply (fpsh_sub RNG DFX 128); [exact (ifp_rsD C) | lia | lia | lia].
Qed.

Lemma lc_rng : rng RNG LC (4 * LCN).
Proof. exact (ctab_rng (is_lencode s) (ifp_r_lencode C)). Qed.
Lemma dc_rng : rng RNG DC (4 * DCN).
Proof. exact (ctab_rng (is_distcode s) (ifp_r_distcode C)). Qed.
Lemma lc_rsh : fpsh RNG LC (4 * LCN).
Proof. exact (ctab_rsh (is_lencode s) (ifp_r_lencode C)). Qed.
Lemma dc_rsh : fpsh RNG DC (4 * DCN).
Proof. exact (ctab_rsh (is_distcode s) (ifp_r_distcode C)). Qed.
End Tables.
