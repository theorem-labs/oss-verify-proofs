



(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's repeat code 17 over the
   relation, on IbA_Cl3a's walks: NEEDBITS(here.bits + 3) with at most one byte (or in() refusing, to inf_leave), then
   DROPBITS / BITS(3) / DROPBITS (IbA_Cl6a.r17_fin) and the shared end (IbA_Cl12a.cl_tail_rel). Through NEEDBITS s4 is
   here.bits + 3 and s9 the bit counter: only IBFIXL holds until r17_fin sets s4 = S + 144 again, and the check
   reloads s9 = in_desc.
   zlib 1.4 (                       ): s4 = here.bits + 3 and s6 = the PULL's bits copy through NEEDBITS (IBFIXL),
   s10 = ZP throughout (in() refusing goes through IbA_Cl9a.ib_in_null_atS3), r17_fin reloads s8 = &codes from frame
   80 and s4 = nlen's shadow address from frame 32; the BAD end also states left's cell 392. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbA_Sto6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab13a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab16a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl1b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl6c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl6d. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl10a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Cl12a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac sp_has_dn P := lazymatch P with | _ \/ _ => idtac | ~ _ => idtac | ?A /\ ?B => first [ sp_has_dn A | sp_has_dn B ] end.
Local Ltac sp_dhide := repeat match goal with H : ?P |- _ => sp_has_dn P; change (id P) in H end.
Local Ltac sp_dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac sp_dstg tac := first [ solve [ tac ] | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
                                | solve [ sp_dshow; tac ] ].
Local Ltac sp_lia := sp_dhide; sp_dstg ltac:(lia).
Local Ltac sp_len := first [ solve [ rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                     sp_lia ] | tb_len ].
Local Ltac clA_feedF W :=
  repeat match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ => match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [eassumption | (clA_keepr; eassumption) | lia | (clA_keepr; lia)];
               specialize (W H); clear H
  end.

(** a repeat's BITS(n) after DROPBITS(here.bits), and its state's hold and bits (J6BP/IbA_Cl13p) *)
Lemma rep_b_eq : forall here n w, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here -> 0 <= n <= 32 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_b here n w = (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) mod 2 ^ n.
Proof.
  intros here n w Hh Hb Hn. unfold rep_b, dropw. cbn [w_r wset_r ir_hold irset_bits irset_hold].
  rewrite Z.shiftr_div_pow2 by lia. apply BITSv_mod; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | lia].
Qed.
Lemma rep_w_hold : forall here n w, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here -> 0 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_w here n w)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) / 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here / 2 ^ n.
Proof.
  intros here n w Hb Hn. unfold rep_w, dropw. cbn [w_r wset_r ir_hold irset_bits irset_hold].
  rewrite !Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma rep_w_bits : forall here n w, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here -> 0 <= n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_w here n w)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here - n.
Proof.
  intros here n w Hb Hn Hr. unfold rep_w, dropw. cbn [w_r wset_r ir_bits irset_bits irset_hold].
  rewrite (wrap32_id (ir_bits (w_r w) - code_bits here)) by lia. apply wrap32_id. lia.
Qed.

(** a repeat's end never asks for input *)
Lemma cl_end_nleave : forall lc w wl, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.cl_end lc w <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave wl.
Proof.
  intros [[len copy]|] w wl.
  - destruct (Z_lt_le_dec (is_nlen (w_s w) + is_ndist (w_s w)) (is_have (w_s w) + copy)) as [H|H].
    + rewrite (end_bad len copy w H). discriminate.
    + rewrite (end_ok len copy w H). discriminate.
  - rewrite end_none. discriminate.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section ClR17.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).

  (** what the repeat path keeps from here to NEEDBITS's end. BOTH (b3): IbA_Tab13a.tkeepc; here.bits in s4 = x20
      and here >> 8 in s6 = x22 (the shift count of DROPBITS(here.bits)); a7, t3, t4 / t5 / t6 *)
  Definition rpk (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (R : bvmap 5 word) (M : word -> option byte) (here : Z) : Prop :=
    let w := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx in let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab8a.IBVARS3 w R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.tkeepc v w R M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab13a.tfr2 v M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v s M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (here / 2 ^ 8)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 (S + 1384) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 136) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 160) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_next s).

  (** the end of a repeat trip, the relation's way *)
  Definition rep_post (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (pc0 : Z)
             (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ares bool) : Prop :=
    match r with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun true w' => exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl2a.cl_J) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w') I0 M1 /\ HP M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl11a.clk v w' R1 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') M1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w') = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun false w' => exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx w') I0 M1 /\ HP M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v w' R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v w' R1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w'))
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave wl => exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc0) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl9a.leave_postS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.mkB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.set_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.null_in wl) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_BUF_ERROR) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i bx) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_o bx)) M R1 M1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.

  (** from NEEDBITS's end (r17_D) to the end of the trip *)
  Lemma cl_r17_after : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M -> HP M -> rpk bx R M here -> 0 <= here < 2 ^ 32 ->
    1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= 7 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here + 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < 64 ->
    257 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 286 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 30 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) ->
    rep_post bx I0 R M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl3a.r17_D (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.cl_end (Some (0, 3 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_b here 3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.rep_w here 3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))).
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M here HM HPM (HF & HV & TK & T2 & TC & G20 & G22 & G17 & G28 & G29 & G30 & G31 & C104 & C120 & C144)
           Hhe Hcb Hb Hnl Hnd Hhv.
    clA_ctx v C HM.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof TK as (T27 & T19 & CL & TF & Hlf & CPt & Hb' & Hh & Hin).
    assert (Hcb7 : 0 <= code_bits here <= 7) by lia.
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    set (w := b_w bx) in *.
    assert (H64 : 0 <= ir_hold (w_r w) < 2 ^ 64).
    { split; [lia|]. eapply Z.lt_le_trans; [apply Hh|]. apply Z.pow_le_mono_r; lia. }
    (* BOTH (b3): the block reads no memory; the shift count is here >> 8 in x22 *)
    pose proof (r17_fin M R (ir_hold (w_r w)) (ir_bits (w_r w)) here) as W. clA_feedF W.
    destruct W as (R1 & MS1 & R1_11 & R1_12 & R1_25 & R1_21 & FR1).
    rewrite <- (rep_b_eq here 3 w) in R1_12 by lia.
    rewrite <- (rep_w_hold here 3 w) in R1_25 by lia.
    rewrite <- (rep_w_bits here 3 w) in R1_21 by lia.
    assert (Rb : 0 <= rep_b here 3 w < 8)
      by (rewrite rep_b_eq by lia; change 8 with (2 ^ 3); apply Z.mod_pos_bound; lia).
    assert (HM3 : IBMEM v (bset_w bx (rep_w here 3 w)) I0 M).
    { apply (ibmem_ws v C bx _ I0 M HM); [| reflexivity | reflexivity | reflexivity | reflexivity].
      exact (ibmem_sf v _ _ _ HM). }
    assert (HF1 : IBFIXL v R1) by (unfold IBFIXL; clA_keepr; repeat split; assumption).
    assert (HV3 : IBVARS3 (rep_w here 3 w) R1).
    { unfold IBVARS3. split; [exact R1_25|]. split; [exact R1_21|]. clA_keepr. exact V24. }
    assert (TK3 : tkeepc v (rep_w here 3 w) R1 M).
    { unfold tkeepc. cbv zeta. rewrite (rep_w_bits here 3 w), (rep_w_hold here 3 w) by lia.
      split; [clA_keepr; exact T27|]. split; [clA_keepr; exact T19|]. split; [exact CL|]. split; [exact TF|].
      split; [exact Hlf|]. split; [exact CPt|]. split; [lia|].
      split.
      { split; [apply Z.div_pos; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply Z.pow_pos_nonneg; lia]|].
        apply shiftr_lt_pow2; [| lia].
        split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] | apply shiftr_lt_pow2; lia]. }
      exact Hin. }
    pose proof (cl_tail_rel v C RNG FP HP HP_mf (bset_w bx (rep_w here 3 w)) I0 R1 M 0 (3 + rep_b here 3 w) HM3 HPM HF1 HV3
                  TK3 T2 TC ltac:(clA_keepr; exact G17) ltac:(clA_keepr; exact G28) ltac:(clA_keepr; exact G29)
                  ltac:(clA_keepr; exact G30) ltac:(clA_keepr; exact G31)
                  R1_11 ltac:(rewrite R1_12; f_equal; lia) C104 C120 C144
                  ltac:(lia) ltac:(lia)
                  Hnl Hnd Hhv) as P.
    cbv zeta in P. rewrite b_w_bset in P.
    unfold rep_post.
    revert P. destruct (cl_end (Some (0, 3 + rep_b here 3 w)) (rep_w here 3 w)) as [[|] w' | wl | rc w'];
      intros P; [| | destruct P | destruct P].
    - destruct P as (R2 & M2 & MS2 & MF2 & HM2 & HP2 & HK2 & TC2 & Er & Ec & Em & El & En & Enl & End & Eh).
      exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [exact MF2|]. split; [exact HM2|]. split; [exact HP2|]. split; [exact HK2|]. split; [exact TC2|].
      split; [exact Ec|]. split; [exact Em|]. split; [exact El|]. split; [exact En|]. split; [exact Enl | exact End].
    - destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
  Qed.

  (** repeat code 17 from here: NEEDBITS (at most one byte, or in() refusing), then the end *)
  Lemma cl_r17_rel : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (here : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl9a.clc v HP bx I0 R M here -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val here = 17 ->
    rep_post bx I0 R M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Cl1a.cl_C (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.abind (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.cl_need here) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_ClMa.cl_end (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)).
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M here HC Hv.
    destruct HC as (HM & HPM & HF & HV & TK & T2 & TC & G17 & G28 & G29 & G30 & G31 & C104 & C120 & C144 & Hnx & HI
                    & Hm & Hn & Hz & Hlt & (i & Hi & Ehere) & G12 & G22 & G20 & G18 & Hhe & Hcb & Hcbb).
    clA_ctx v C HM.
    pose proof (bm_arrs _ _ _ _ HM) as (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & _).
    (* BOTH (b3): the frame slots by their both numbers *)
    assert (C456 : cell s6a_segs M (FA + 456) 8 CP) by tb_fs.
    assert (C448 : cell s6a_segs M (FA + 448) 8 AddrAU.f_ib_in) by tb_fs.
    assert (C472 : cell s6a_segs M (FA + 472) 8 (NF + 32)) by tb_fs.
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4). pose proof HV as (V25 & V21 & V24).
    pose proof TK as (T27 & T19 & CL & TF & Hlf & CPt & Hb & Hh & Hin).
    pose proof T2 as (T8 & T272 & T264).
    pose proof HI as (Hnl & Hnd & Hhv & _).
    assert (HFA : 0 < FA < 2 ^ 59) by lia. assert (HS : 0 < S < 2 ^ 47) by lia.
    assert (HNF : 0 < NF < 2 ^ 47) by lia. assert (HCP : 0 <= CP < 2 ^ 63) by lia.
    assert (Hcb7 : 0 <= code_bits here <= 7) by lia.
    assert (HMw : IBMEM v (bset_w bx (b_w bx)) I0 M) by (rewrite bset_w_self; exact HM).
    assert (HK : rpk bx R M here).
    { unfold rpk. split; [exact (IBFIX_L v R HF)|]. split; [exact HV|]. split; [exact TK|]. split; [exact T2|].
      split; [exact TC|]. split; [exact G20|]. split; [exact G22|]. split; [exact G17|]. split; [exact G28|].
      split; [exact G29|]. split; [exact G30|]. split; [exact G31|].
      split; [exact C104|]. split; [exact C120 | exact C144]. }
    set (w := b_w bx) in *.
    subst here. set (here := arr_get (is_codes (w_s w)) i) in *.
    unfold abind at 1.
    destruct (Z_le_gt_dec (code_bits here + 3) (ir_bits (w_r w))) as [Hgo|Hlow].
    - (* enough bits *)
      rewrite (need17 here w w Hv (needbits_k_done 8 _ w Hgo)).
      (* BOTH (b3): here by value in x12 (no table read); need = here.bits + 3 goes to x26 *)
      pose proof (r17_skip M R (code_bits here) (ir_bits (w_r w)) here) as W. clA_feedF W.
      destruct W as (R1 & MS1 & R1_26 & FR1).
      assert (HK1 : rpk bx R1 M here).
      { destruct HK as (K1 & K2 & K3 & K4 & K5 & K20 & K22 & K17 & K28 & K29 & K30 & K31 & K7). unfold rpk. fold w.
        split; [unfold IBFIXL; clA_keepr; exact K1|]. split; [unfold IBVARS3; clA_keepr; exact K2|].
        split; [unfold tkeepc; cbv zeta; clA_keepr; exact K3|]. split; [exact K4|]. split; [exact K5|].
        split; [clA_keepr; exact K20|]. split; [clA_keepr; exact K22|]. split; [clA_keepr; exact K17|].
        split; [clA_keepr; exact K28|]. split; [clA_keepr; exact K29|]. split; [clA_keepr; exact K30|].
        split; [clA_keepr; exact K31 | exact K7]. }
      pose proof (cl_r17_after bx I0 R1 M here HM HPM HK1 Hhe Hcb ltac:(fold w; lia) Hnl Hnd ltac:(fold w; lia)) as P.
      fold w in P. unfold rep_post in P |- *. cbv beta iota.
      destruct (cl_end (Some (0, 3 + rep_b here 3 w)) (rep_w here 3 w)) as [[|] w' | wl | rc w'] eqn:Ece;
        [| | exfalso; exact (cl_end_nleave _ _ _ Ece) | destruct P].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
      + destruct P as (R2 & M2 & MS2 & Rest). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact Rest].
    - pose proof (r17_loop M R (code_bits here) (ir_bits (w_r w)) here) as W. clA_feedF W.
      destruct W as (R1 & MS1 & R1_26 & FR1).
      destruct (Z.eq_dec (ir_have (w_r w)) 0) as [H0|H1].
      + (* nothing unread: in() refuses *)
        assert (NB : NEEDBITS (code_bits here + 3) w = ALeave w) by (apply nb_leave; lia).
        assert (CN : cl_need here w = ALeave w).
        { apply need_leave; [lia|]. rewrite Hv. exact NB. }
        rewrite CN. unfold rep_post.
        rewrite H0 in V24.
        pose proof (r17_call RNG M R1 FA NF CP) as W2. clA_feedF W2.
        destruct W2 as (R2 & MS2 & R2_10 & R2_11 & R2_1 & FR2).
        assert (RET : ret_ok (zw r17_R)) by (unfold r17_R, ret_ok, v_jalr, jalr_tgtZ; apply bv_eq; vm_compute; reflexivity).
        assert (R264 : 0 <= (S + 136) / 2 ^ 3 + 2147450880 < 2 ^ 64)
          by (pose proof (Z.div_pos (S + 136) (2 ^ 3) ltac:(lia) ltac:(lia));
              pose proof (Z.div_le_upper_bound (S + 136) (2 ^ 3) (2 ^ 47) ltac:(lia) ltac:(lia)); lia).
        assert (R272 : 0 <= (S + 120) / 2 ^ 3 + 2147450880 < 2 ^ 64)
          by (pose proof (Z.div_pos (S + 120) (2 ^ 3) ltac:(lia) ltac:(lia));
              pose proof (Z.div_le_upper_bound (S + 120) (2 ^ 3) (2 ^ 47) ltac:(lia) ltac:(lia)); lia).
        (* BOTH (b3): the return leg reloads t6 / t5 from frames 264 / 272 and a7 from frame 472 and copies s11
           into t4: it keeps IBFIX's six registers (IbA_Cl9a.ib_in_null_atSG) *)
        destruct (ib_in_null_atSG v C RNG FP r17_R bx w I0 R2 M RET
                    ltac:(intros M0 R0 H H9' FRM;
                          destruct (r17_ret_fail RNG M0 R0 FA NF (bv_unsigned (getr R0 27))
                                      ((S + 136) / 2 ^ 3 + 2147450880) ((S + 120) / 2 ^ 3 + 2147450880)
                                      H9' H (eq_sym (zw_u (getr R0 27))) HFA HNF (u64_range (getr R0 27)) R264 R272
                                      (FRM 264 _ ltac:(lia) ltac:(lia) T264) (FRM 272 _ ltac:(lia) ltac:(lia) T272)
                                      (FRM 472 _ ltac:(lia) ltac:(lia) C472) FpF)
                            as (R0' & MS0 & _ & R17 & _ & F0);
                          exists R0'; split; [exact MS0|]; split; [exact R17|];
                          split; [apply F0; reflexivity|]; split; [apply F0; reflexivity|];
                          split; [apply F0; reflexivity|]; split; [apply F0; reflexivity|];
                          split; [apply F0; reflexivity | apply F0; reflexivity])
                    HMw ltac:(unfold IBFIX; clA_keepr; exact HF)
                    H0 CL R2_10 R2_11 R2_1 Hn Hz)
          as (R' & M' & MS' & POST).
        exists R', M'. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS'))|].
        exact POST.
      + (* one byte off next *)
        destruct (tab_in_rng v C RNG FP bx I0 M HM H1)
          as (P & L & FpP & FpPs & HP0 & HP1 & HL & HPL & Hx & Hxe & HL31 & AmP & DPN & Zp).
        pose proof (bm_inrng _ _ _ _ HM) as (Hv0 & _).
        pose proof (bm_in _ _ _ _ HM) as Min. pose proof (bm_next _ _ _ _ HM) as Cnx.
        fold w in Hx, Hxe, Hv0, Min, Cnx.
        assert (Hh31 : ir_have (w_r w) < 2 ^ 31) by lia.
        pose proof (Min 0 ltac:(lia)) as Cby. cbv beta in Cby. rewrite Z.mul_0_r, !Z.add_0_r in Cby.
        pose proof (Hin 0 ltac:(lia)) as Hby. rewrite Z.add_0_r in Hby.
        set (x := I0 + ir_next (w_r w)) in *.
        set (byte := arr_get (ic_input (w_c w)) (ir_next (w_r w))) in *.
        assert (WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 40 -> M y <> None)
          by (intros y Hy; apply (bm_map_N _ _ _ _ HM); unfold IB_NFR; lia).
        destruct (pull1_vals w ltac:(lia) Hh Hby ltac:(lia)) as (Ph & Pb & Pv & Ph2).
        rewrite (need17 here w (pull1 w) Hv (nb_pull 7 (code_bits here + 3) w ltac:(lia) H1 ltac:(rewrite Pb; lia))).
        (* BOTH (b3): the UBSan check of the pull needs 0 < next: tab_in_rng's 0 < P *)
        assert (Hx0 : 0 < x) by lia.
        assert (Hnd14 : 0 <= code_bits here + 3 <= 14) by lia.
        assert (Hhv31 : 0 < ir_have (w_r w) < 2 ^ 31) by lia.
        pose proof (r17_done M R1 NF x byte P L (code_bits here + 3)) as W2. clA_feedF W2.
        specialize (W2 (ir_hold (w_r w)) (ir_bits (w_r w)) (ir_have (w_r w))). clA_feedF W2.
        destruct W2 as (R2 & MS2 & R2_25 & R2_21 & R2_18 & R2_24 & FR2).
        replace (byte * 2 ^ ir_bits (w_r w) + ir_hold (w_r w)) with (ir_hold (w_r w) + byte * 2 ^ ir_bits (w_r w))
          in R2_25 by lia.
        pose proof (ibmem_pull1 v C bx I0 M HM ltac:(fold w; lia)) as HM1. fold w x in HM1.
        set (M1 := wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 (x + 1))) in *.
        assert (MF1 : ib_mframe v M M1) by (subst M1; clA_mfr 1).
        assert (Wo : forall a n y, 0 <= a -> a + Z.of_nat n <= 2 ^ 64 -> (a + Z.of_nat n <= NF + 32 \/ NF + 40 <= a) ->
                       cell s6a_segs M a n y -> cell s6a_segs M1 a n y).
        { intros a n y Ha0 Ha1 Ha Cy. subst M1. apply cell_write_other; [exact Cy | ..]; rewrite ?length_Z_to_le_bytes; lia. }
        assert (HK2 : rpk (bset_w bx (pull1 w)) R2 M1 here).
        { destruct HK as (K1 & K2 & K3 & K4 & K5 & K20 & K22 & K17 & K28 & K29 & K30 & K31 & K7 & K8 & K9).
          unfold rpk. rewrite b_w_bset.
          change (w_s (pull1 w)) with (w_s w).
          split; [unfold IBFIXL; clA_keepr; exact K1|].
          split; [unfold IBVARS3; rewrite Ph, Pb, Pv; split; [exact R2_25|]; split; [exact R2_21 | exact R2_24]|].
          split.
          { unfold tkeepc. cbv zeta. change (ir_left (w_r (pull1 w))) with (ir_left (w_r w)).
            change (ir_put (w_r (pull1 w))) with (ir_put (w_r w)).
            split; [clA_keepr; exact T27|]. split; [clA_keepr; exact T19|].
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact CL]|].
            split; [subst M1; apply tfr_w; [exact C | exact TF | idtac ..]|]. 3: first [ solve [ rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; sp_dhide; unfold id in DfN; lia ] | sp_len ]. 2: sp_len. 1: sp_len. split; [exact Hlf|].
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact CPt]|].
            split; [rewrite Pb; lia|]. split; [exact Ph2|].
            intros j Hj. rewrite Pv in Hj. unfold pull1. cbn [w_c w_r wset_r ir_next].
            replace (ir_next (w_r w) + 1 + j) with (ir_next (w_r w) + (1 + j)) by lia. apply Hin. lia. }
          split.
          { destruct K4 as (A8 & A272 & A264). unfold tfr2.
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A8]|].
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A272] |]. apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A264]. }
          split.
          { destruct K5 as (A128 & A132 & A136 & A140). unfold tcells.
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A128]|].
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A132]|].
            split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A136] |]. apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact A140]. }
          split; [clA_keepr; exact K20|]. split; [clA_keepr; exact K22|]. split; [clA_keepr; exact K17|].
          split; [clA_keepr; exact K28|]. split; [clA_keepr; exact K29|]. split; [clA_keepr; exact K30|].
          split; [clA_keepr; exact K31|].
          split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact K7]|].
          split; [apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact K8] |]. apply Wo; [sp_lia | cbn; sp_lia | cbn; sp_lia | exact K9]. }
        pose proof (cl_r17_after (bset_w bx (pull1 w)) I0 R2 M1 here HM1 (HP_mf M M1 HPM MF1) HK2 Hhe Hcb
                      ltac:(rewrite b_w_bset, Pb; lia) ltac:(rewrite b_w_bset; exact Hnl) ltac:(rewrite b_w_bset; exact Hnd)
                      ltac:(rewrite b_w_bset; change (w_s (pull1 w)) with (w_s w); fold w in Hhv, Hlt; lia)) as PP.
        rewrite b_w_bset in PP. unfold rep_post in PP |- *. cbv beta iota.
        destruct (cl_end (Some (0, 3 + rep_b here 3 (pull1 w))) (rep_w here 3 (pull1 w))) as [[|] w' | wl | rc w']
          eqn:Ece; [| | exfalso; exact (cl_end_nleave _ _ _ Ece) | destruct PP].
        * destruct PP as (R3 & M3 & MS3 & MF3 & HM3 & HP3 & HK3 & TC3 & Ec & Em & El & En & Enl & End).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF3)|].
          rewrite bset_w_twice in HM3. split; [exact HM3|]. split; [exact HP3|]. split; [exact HK3|].
          split; [exact TC3|]. split; [exact Ec|]. split; [exact Em|]. split; [exact El|]. split; [exact En|].
          split; [exact Enl | exact End].
        * destruct PP as (R3 & M3 & MS3 & MF3 & HM3 & HP3 & HH3 & HV3).
          exists R3, M3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
          split; [exact (ib_mframe_trans v _ _ _ MF1 MF3)|].
          rewrite bset_w_twice in HM3. split; [exact HM3|]. split; [exact HP3|]. split; [exact HH3 | exact HV3].
  Qed.
End ClR17.
End FXG.
