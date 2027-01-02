(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwbodyFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_uwFromWinF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_updwinFW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookFW.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac hide_ors := repeat match goal with H : ?A \/ ?B |- _ => change (id (A \/ B)) in H end.
Local Ltac unhide_ors := repeat match goal with H : id (?A \/ ?B) |- _ => change (A \/ B) in H end.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n).
Local Notation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
Local Notation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.

 
 
 
Definition eqonU (m m' : mem) (a : Z) : Prop :=
  m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a) <> None -> wview psegsAUS m' (Mem.wa a) <> None).

Lemma bytes_at_eqonU : forall m m' A bs, bytes_at psegsAUS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (Mem.wa a) = m (Mem.wa a)) -> bytes_at psegsAUS m' A bs.
Proof.
  intros m m' A bs (Ha & Hl & H) E. split; [lia|]. split; [lia|].
  intros i Hi. unfold Mem.mrd. rewrite E by lia. apply H. exact Hi.
Qed.

Lemma rw_cells_eqonU : forall m m' A cs, rw_cells psegsAUS m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> eqonU m m' a) -> rw_cells psegsAUS m' A cs.
Proof.
  intros m m' A cs [[Hwf Hb] (Hw0 & Hw1 & Hw)] E. split; [split; [exact Hwf|]|].
  - eapply bytes_at_eqonU; [exact Hb|]. rewrite cells_bytes_length by assumption. intros a Ha. apply (E a Ha).
  - split; [lia|]. split; [lia|]. intros i Hi. apply (E (A + i) ltac:(lia)). apply Hw. exact Hi.
Qed.

Lemma stk_eqonU : forall m m' lo hi, stk psegsAUS m lo hi -> (forall a, lo <= a < hi -> eqonU m m' a) -> stk psegsAUS m' lo hi.
Proof.
  intros m m' lo hi (S0 & S1 & S2) E. split; [exact S0|]. split; [exact S1|].
  intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). destruct (E a Ha) as [E1 E2]. split; [exact (E2 WV)|].
  exists b. rewrite <- Hb. unfold Mem.mrd. rewrite E1. reflexivity.
Qed.

Lemma u8ro_eqonU : forall m m' A bs, u8ro psegsAUS m A bs ->
  (forall a, A <= a < A + Z.of_nat (length bs) -> m' (Mem.wa a) = m (Mem.wa a)) -> u8ro psegsAUS m' A bs.
Proof. intros m m' A bs H E. unfold u8ro in *. eapply bytes_at_eqonU; [exact H|]. exact E. Qed.

 
Lemma mem_inv_munch1U : forall a b (m m' : mem), mem_inv psegsAUS m -> munch [(a, b)] m m' -> AddrAUS.img_hi <= a ->
  mem_inv psegsAUS m'.
Proof.
  intros a b m m' MI MU HA x v Hx.
  destruct (Z_lt_le_dec (bv_unsigned x) a) as [L|L].
  - rewrite (MU x ltac:(cbn [outside]; split; [lia| exact I])) in Hx. exact (MI x v Hx).
  - apply ref_ro_addr_false. right. lia.
Qed.

 
Lemma implMDA_post_evtU : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s (Q Q' : A -> PStateA -> footprint -> machine_state -> Prop) ms,
  ImplA.implMDA RNG c s Q' ms ->
  (forall a s' RNG' ms', Q' a s' RNG' ms' -> ExecF.evtF psegsAUS RNG' (Q a s' RNG') ms') ->
  ImplA.implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q Q' ms H HQ. unfold ImplA.implMDA in *.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.SysStepF.implF_epost_evtF; [exact H|].
  intros [a s'] RNG' ms' Hp. cbn in *. apply HQ. exact Hp.
Qed.

Lemma uwA_fp_le : forall RNG RNG' sp pv S, fp_le RNG RNG' -> uwA_fp RNG sp pv S -> uwA_fp RNG' sp pv S.
Proof.
  intros RNG RNG' sp pv S LE (R1 & R2 & R3 & R4 & R5 & R6).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.rng_fp_le; eassumption.
Qed.

Lemma munch_eqonU : forall W (m m' : mem) a, munch W m m' -> wmono psegsAUS m m' -> 0 <= a < 2^64 -> outside W a ->
  eqonU m m' a.
Proof.
  intros W m m' a MU WM Ha O. split; [apply MU; rewrite Mem.wa_unsigned by exact Ha; exact O| apply WM].
Qed.

Lemma eqonU_trans : forall m1 m2 m3 a, eqonU m1 m2 a -> eqonU m2 m3 a -> eqonU m1 m3 a.
Proof. intros m1 m2 m3 a [E1 W1] [E2 W2]. split; [congruence| intros H; apply W2, W1, H]. Qed.

 
Lemma aef_cells_eqonU : forall (m m' : mem) (d : DS), aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d ->
  (forall a, AddrAUS.img_lo <= a < AddrAUS.img_hi -> eqonU m m' a) -> aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d (A1 & A2 & A3 & rest & RL & A4) E.
  split; [|split; [|split]].
  - eapply rw_cells_eqonU; [exact A1|]. intros a Ha. apply E. cbn [cells_size csize] in Ha.
    unfold PAEF_BLOCK in *. lia.
  - eapply rw_cells_eqonU; [exact A2|]. intros a Ha. apply E. cbn [cells_size csize] in Ha.
    unfold PAEF_BLOCK in *. lia.
  - eapply rw_cells_eqonU; [exact A3|]. intros a Ha. apply E. cbn [cells_size csize] in Ha.
    unfold PAEF_BLOCK in *. lia.
  - exists rest. split; [exact RL|]. eapply rw_cells_eqonU; [exact A4|]. intros a Ha. apply E.
    cbn [cells_size csize] in Ha. unfold PAEF_EXT in *. lia.
Qed.

 
Lemma shz0_of_ablockU : forall (m : mem) (A n P len : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  P mod 8 = 0 -> len mod 8 = 0 -> A <= P -> P + len <= A + n -> 0 < len ->
  shz0 psegsAUS m P len.
Proof.
  intros m A n P len SB A0 AN AM PM LM PA PL L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

 
Lemma shadow_back_rangeU : forall X n a, 0 <= X -> 0 < n -> X mod 8 = 0 ->
  shadow_of X <= a < shadow_of X + Z.of_nat (nshz X n) -> SHB <= a /\ X <= 8 * (a - SHB) < X + n.
Proof.
  intros X n a H0 Hn HM Ha. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
  change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

 
Definition hideU (P : Prop) : Prop := P.
Lemma hideU_intro : forall P : Prop, P -> hideU P. Proof. intros P H. exact H. Qed.

 
Definition in_lbU (LB : list ablock) (P n : Z) : Prop :=
  exists p A k, In (HB p A k) LB /\ A <= P /\ P + n <= A + k.



Lemma shz0_6468U : forall (m : mem) S, S mod 8 = 0 -> 0 <= S -> shz0 psegsAUS m (S + 64) 32 -> shz0 psegsAUS m (S + 68) 28.
Proof.
  intros m S H8 H0 H. unfold shz0 in *.
  replace (shadow_of (S + 68)) with (shadow_of (S + 64))
    by (unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  replace (nshz (S + 68) 28) with (nshz (S + 64) 32)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; f_equal; Z.div_mod_to_equations; lia).
  exact H.
Qed.
