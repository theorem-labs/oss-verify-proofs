(*         (          , normal-mode inflate_fast in the footprint form): J6A/IfShA's Tables section over
   J6AF/IfCtxF.iff_preA (inflate.c's fixed tables from J6A/InflRod6a, as IfShA has them), and the footprint of the two
   code tables the loop reads (lencode / distcode: an rng over the table and an fpsh over its shadow, inside the
   state's codes area or a fixed table). ffshA / memi_shf re-declared (same names) with the window's shz and amem_rng
   asked only for a non-empty window, as the contract states them (IfSpecF). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout InflMem InffastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InffastCtxa IfSpec6a InflRod6a IfShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6AF Require Import IfCtxF IfFpTacF.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** J6A/IfShA.ffshA with the window's two facts guarded by a non-empty window (the same name and projections, so the
    J6A walks' texts read it unchanged) *)
Record ffshA (segs : list Segment) (mem : word -> option byte) (sp ZP S I0 P0 WB IN ON WN LFX DFX : Z) : Prop := FFSH {
  fs_Z : shz0 segs mem ZP 112; fs_S : shz0 segs mem S 7176;
  fs_I : shz segs mem I0 IN; fs_P : shz segs mem P0 ON; fs_W : 0 < WN -> shz segs mem WB WN;
  fs_L : shz0 segs mem LFX 2048; fs_D : shz0 segs mem DFX 128;
  fr_f : amem_rng sp 240; fr_Z : amem_rng ZP 112; fr_S : amem_rng S 7176;
  fr_I : amem_rng I0 IN; fr_P : amem_rng P0 ON; fr_W : 0 < WN -> amem_rng WB WN;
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
  split; [intros Hn; exact (memi_shz R1 R5 SV m ob WB WN HM (R6 Hn) Hn (Z5 Hn))|].
  split; [exact (memi_shz0 R1 R5 SV m ob LFX 2048 HM R7 ltac:(lia) Z6)|].
  exact (memi_shz0 R1 R5 SV m ob DFX 128 HM R8 ltac:(lia) Z7).
Qed.

Section Tables.
Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : inflate_state} {c : icall} {r : iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : footprint}.
Variable C : iff_preA RNG s6a_segs LFIX6a DFIX6a ROD6a_LO ROD6a_HI IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation LC := (codeptr_addr LFIX6a DFIX6a S (is_lencode s)).
Local Notation DC := (codeptr_addr LFIX6a DFIX6a S (is_distcode s)).
Local Notation LCN := (ctab_len (is_lencode s)).
Local Notation DCN := (ctab_len (is_distcode s)).
Local Notation LF1 := (FF1 sp P0 (arr_len (ic_outbuf c))).
Local Notation FI := (FINV mem sp P0 (arr_len (ic_outbuf c)) ZP S).

Lemma rod6a_of_FINV1 : forall m, FI LF1 m -> rod6a_clear m.
Proof. intros m HM x Hx. exact (FINV1_rod C m HM x Hx). Qed.

Lemma lencode_cellsA : forall m, FI LF1 m -> cells s6a_segs m LC 4 4 LCN (code_at s (is_lencode s)).
Proof.
  intros m HM. pose proof (ifp_r_lencode C) as Hr.
  destruct (is_lencode s) as [ofs| |] eqn:E.
  - apply (FINV1_ctab_dyn C m ofs HM). exact Hr.
  - cbn [codeptr_addr ctab_len code_at]. exact (lenfix6a_cells m (rod6a_of_FINV1 m HM)).
  - cbn [codeptr_addr ctab_len code_at]. exact (distfix6a_cells m (rod6a_of_FINV1 m HM)).
Qed.

Lemma distcode_cellsA : forall m, FI LF1 m -> cells s6a_segs m DC 4 4 DCN (code_at s (is_distcode s)).
Proof.
  intros m HM. pose proof (ifp_r_distcode C) as Hr.
  destruct (is_distcode s) as [ofs| |] eqn:E.
  - apply (FINV1_ctab_dyn C m ofs HM). exact Hr.
  - cbn [codeptr_addr ctab_len code_at]. exact (lenfix6a_cells m (rod6a_of_FINV1 m HM)).
  - cbn [codeptr_addr ctab_len code_at]. exact (distfix6a_cells m (rod6a_of_FINV1 m HM)).
Qed.

(** the code tables' footprint *)
Lemma ctab_rng : forall cp, match cp with CDyn ofs => 0 <= ofs <= 1444 | _ => True end ->
  rng RNG (codeptr_addr LFIX6a DFIX6a S cp) (4 * ctab_len cp).
Proof.
  intros cp Hr.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *.
  - apply (rng_sub RNG S 7176); [exact (ifp_rgS C) | lia | lia].
  - apply (rng_sub RNG LFIX6a 2048); [exact (ifp_rgL C) | lia | lia].
  - apply (rng_sub RNG DFIX6a 128); [exact (ifp_rgD C) | lia | lia].
Qed.

Lemma ctab_rsh : forall cp, match cp with CDyn ofs => 0 <= ofs <= 1444 | _ => True end ->
  fpsh RNG (codeptr_addr LFIX6a DFIX6a S cp) (4 * ctab_len cp).
Proof.
  intros cp Hr. pose proof (ifp_S C) as HS.
  destruct cp as [ofs| |]; cbn [codeptr_addr ctab_len] in *.
  - apply (fpsh_sub RNG S 7176); [exact (ifp_rsS C) | lia | lia | lia].
  - apply (fpsh_sub RNG LFIX6a 2048); [exact (ifp_rsL C) | lia | lia | lia].
  - apply (fpsh_sub RNG DFIX6a 128); [exact (ifp_rsD C) | lia | lia | lia].
Qed.

(** a copy source's byte (window or output) and its shadow are in the footprint *)
Lemma src_fpA : forall bnd fr, src_ok (arr_len (is_window s)) bnd fr -> bnd <= arr_len (ic_outbuf c) ->
  rng RNG (faddr WB P0 fr) 1 /\ fpsh RNG (faddr WB P0 fr) 1.
Proof.
  intros bnd fr H Hb. destruct fr as [i|i]; cbn [src_ok faddr] in *.
  - split; [apply (rng_sub RNG WB (arr_len (is_window s))); [exact (ifp_rgW C ltac:(lia)) | lia | lia]|].
    apply (fpsh_sub RNG WB (arr_len (is_window s))); [exact (ifp_rsW C ltac:(lia)) | lia | lia | lia].
  - split; [apply (rng_sub RNG P0 (arr_len (ic_outbuf c))); [exact (ifp_rgP C) | lia | lia]|].
    apply (fpsh_sub RNG P0 (arr_len (ic_outbuf c))); [exact (ifp_rsP C) | lia | lia | lia].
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

(** the J6AF walks' acc_fastF hook (`Local Ltac acc_fastF_hook ::= faddr_acc C.`): an access at a copy source
    `faddr WB P0 fr + ..` gets its rng / fpsh facts from a src_ok premise in context, then acc_coreF *)
Ltac faddr_acc C :=
  match goal with
  | Hs : src_ok _ ?bnd ?fr' |- _ =>
      let H := fresh "Hfp" in let H1 := fresh "Rfp" in let H2 := fresh "Sfp" in
      pose proof (src_fpA C bnd fr' Hs ltac:(lia)) as H;
      rewrite ?faddr_add, ?faddr_succ, ?Nat2Z.inj_add in H; destruct H as [H1 H2]; acc_coreF
  end.

(** an access in the window `WB + ..` (its facts are guarded by a non-empty window, which the walk's bounds give) *)
Ltac win_acc C :=
  let H1 := fresh "Rw" in let H2 := fresh "Sw" in
  pose proof (ifp_rgW C ltac:(lia)) as H1; pose proof (ifp_rsW C ltac:(lia)) as H2; acc_coreF.
