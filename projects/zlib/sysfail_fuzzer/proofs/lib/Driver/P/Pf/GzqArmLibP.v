(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 


 
Abbreviation DIR_lld := {| Printf_model.d_fl := 0; Printf_model.d_w := 0; Printf_model.d_p := -1; Printf_model.d_xp := false;
                           Printf_model.d_t := 100; Printf_model.d_ty := 19 |}.
Lemma conv_pieces_lld : forall cnt v, 0 <= cnt -> cnt + 24 <= INT_MAX -> -2^63 <= v < 2^63 ->
  conv_pieces cnt DIR_lld (PA_li v) = Some (pct_d_conv_pieces v, cnt + pct_d_conv_len v).
Proof.
  intros cnt v Hc Hi Hv.
  unfold conv_pieces, pct_d_conv_pieces, pct_d_conv_len, int_pieces.
  destruct (Z.eq_dec v 0) as [->|NZ].
  - cbv -[tail_pieces].
    rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
    change (zlength (@nil Z)) with 0. cbn. reflexivity.
  - destruct (Z.lt_ge_cases v 0) as [NEG|POS].
    + replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      assert (M1 : v mod 2^64 = v + 2^64) by (Z.div_mod_to_equations; nia).
      rewrite M1.
      replace (9223372036854775807 <? v + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
      replace ((- (v + 2^64)) mod 2^64) with (- v) by (Z.div_mod_to_equations; nia).
      replace (- v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      pose proof (dec_digits_pos (- v) ltac:(lia)) as DP. pose proof (dec_digits_length (- v)) as DL.
      rewrite Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength [45]) with 1; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits (- v)))) (zlength (dec_digits (- v)))) with (zlength (dec_digits (- v))) by lia.
      rewrite Z.leb_refl. change (zlength [45]) with 1. cbn [app]. reflexivity.
    + replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      rewrite (Z.mod_small v (2^64)) by lia.
      replace (9223372036854775807 <? v) with false by (symmetry; apply Z.ltb_ge; lia).
      change (0 =? 0) with true. cbv beta iota zeta.
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
      pose proof (dec_digits_pos v ltac:(lia)) as DP. pose proof (dec_digits_length v) as DL.
      rewrite ?Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits v))) (zlength (dec_digits v))) with (zlength (dec_digits v)) by lia.
      rewrite Z.leb_refl. change (zlength (@nil Z)) with 0. cbn [app]. rewrite ?Z.add_0_l. reflexivity.
Qed.
Ltac pp_stepG := first [ pp_nul | pp_lit
                       | pp_conv conv_pieces_u | pp_conv conv_pieces_lu | pp_conv conv_pieces_d' | pp_conv conv_pieces_ld
                       | pp_conv conv_pieces_lld | pp_conv conv_pieces_x16 | pp_conv conv_pieces_s' ].
Ltac pp_lineG := pp_bounds; eapply renders_intro; [pp_fuel; repeat pp_stepG; reflexivity | pp_concat].

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma rw_cells_nilG : forall m A, 0 <= A <= 2^64 -> rw_cells psegsS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cells_size_map_C8G : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity|]. cbn [map cells_size csize length]. rewrite IH. lia. Qed.
Lemma mod64_mod32G : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. apply Z.mod_mod_divide. exists (2^32). reflexivity. Qed.

 
Lemma mf_sd_pcG : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d. constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Section FrameG.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Lemma presS_monoG : forall F (W W' : Z -> Prop) (m m' : mem), presS F W m m' -> (forall a, W a -> W' a) -> presS F W' m m'.
  Proof.
    intros F W W' m m' PR HW a Ha HC. apply PR; [exact Ha|].
    destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; exact HC].
  Qed.
   
  Lemma rw_cells_presSG : forall F (W : Z -> Prop) (m m' : mem) A cs,
    rw_cells psegsS m A cs -> presS F W m m' -> ac_sp F - S_DS_FRAME <= A ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ W a) -> rw_cells psegsS m' A cs.
  Proof.
    intros F W m m' A cs [[Hwf HB] HW0] PR LoA NW. split; [split; [exact Hwf|]|].
    - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
      rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
      destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
    - destruct HW0 as (W0 & W1' & W2'). split; [exact W0|]. split; [exact W1'|]. intros i Hi.
      destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2'. exact Hi.
  Qed.
End FrameG.
