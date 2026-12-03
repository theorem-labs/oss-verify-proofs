(*            (shared C5               , rules                ):                                   ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                  5 border Require(s) re-pointed at the twin's D17b/ texts, 10 line(s) changed; nothing else differs *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                       no
   machine step of its own; ds_sym and dsE_post are RE-STATED in words for the both walks under them:
   - in at dist_S: the template's two register premises (x24 = S + 140, x20 = the shadow address of state->mode) are
     DROPPED (the both entry loads &distbits from slot 184; nothing of the distance half needs s4 on entry); a7
     (x17) = the address of next and t3 (x28) = 2 are asked (b3's IBHEAD facts); left's cell is FA + 376;
   - at ds_E (dsE_post): the state after DROPBITS with IBFIX and IBVARS3S; here is still BY VALUE in a0 (x10 =
     here32 h: val is its upper half), a1 (x11) = op, a2 (x12) = op & 64, a7 and t3 kept; in() / strm / left are
     not in registers (the both code reloads none of them here);
   - a dry input: BOTH levels' in() returns go to the plain stub + 0x2900 with nothing parked, so both use b3's laid
     IbIn6aW.ib_in_null_at with the return paths IbA_DistSym1c.ds_ret_null / IbA_DistSym2b.ds_ret2_null (two small
     adapters here: ds_ret_null_at, ds_ret2_null_at). The template's local ib_in_null_at2w is NOT in the both text:
     it stood for the ASan second stub; lxA_leave_post is b3's second edition (left at FA + 376, ret in x10 / x18).
   The proof's names V26, V18, V21 are the template's; on both they are x25, x21, x24. *)
(* ZIB_A, arm group LEN (g-residue,           ): the distance symbol, whole, over the walk's relation on the dsl ASan
   image (the twin of                's ds_dec): from the distance code dist_S (after the length's extra bits), the
   model's dist_rest up to its tail against the machine. A symbol ends at the invalid-code test ds_E with the state
   after DROPBITS (both levels' bits on the second-level path). A dry input ends at inf_leave, in() having nothing
   left. The decode writes only `next` (NF + 32).
   zlib 1.4 (G, subagent of           ,           ): dist_S = + 0x1b48, ds_E = + 0x1e38. The premises are IBFIXL,
   IbA_Sto6a.IBVARS3S and TWO register facts of unit-d's dist_entryA: s8 (x24) = S + 140, the address of distbits, and
   s4 (x20) = (S + 108) / 8 + SHB, the shadow address of state->mode, kept through the distance half. At ds_E:
   a1 = op & 64, a3 = op, a4 = val, s10 = the in() pointer and s6 = strm again (both reloaded at dist_B from frames
   400 / 264, so IBFIX holds), s3 = left, s4 as at the entry, IBVARS3S (a2 is a temporary; put stays in frame 296).
   in() refusing goes through the stub + 0x2750 at both levels (IbIn6a.ib_in_null_at2; the second level's return
   frees a4 too: ib_in_null_at2w here). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase InflateInv InflateInvTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenTabp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_Dist0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_LenSym5p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6aW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenTaba. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym1c. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym2b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistSym6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

(* J6BP/IbA_Dist9p's *)
Lemma land240_small : forall op, 0 <= op < 16 -> Z.land op 240 = 0.
Proof.
  intros op H.
  assert (Hc : op = 0 \/ op = 1 \/ op = 2 \/ op = 3 \/ op = 4 \/ op = 5 \/ op = 6 \/ op = 7 \/ op = 8 \/ op = 9
               \/ op = 10 \/ op = 11 \/ op = 12 \/ op = 13 \/ op = 14 \/ op = 15) by lia.
  repeat (destruct Hc as [E|Hc]; [rewrite E; reflexivity|]). rewrite Hc. reflexivity.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Sym.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CSP v).

  (** DROPBITS touches nothing IBMEM reads *)
  Lemma ibmem_drop : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (n I0 : Z) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym0p.lsym_drop n w)) I0 M.
  Proof using.
    intros b w n I0 M HM. destruct HM.
    constructor; cbn [b_w b_i b_o bset_w lsym_drop w_s w_c w_r wset_r irset_bits irset_hold ir_next ir_have ir_put]
      in *; assumption.
  Qed.

  (** both: the two in() return paths of the distance code, in the form b3's IbIn6aW.ib_in_null_at asks *)
  Lemma ds_ret_null_at : forall (M0 : word -> option byte) (R0 : bvmap 5 word), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M0 (FA + 472) 8 (NF + 32) ->
    exists R0', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistSym1c.ds_R) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)
                /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q).
  Proof using C FP.
    intros M0 R0 G10 G9 C472.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    destruct (ds_ret_null RNG M0 R0 FA NF G9 G10 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
      as (R' & MS & Q17 & _ & FR).
    exists R'. split; [exact MS|]. split; [exact Q17 | exact FR].
  Qed.

  Lemma ds_ret2_null_at : forall (M0 : word -> option byte) (R0 : bvmap 5 word), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M0 (FA + 472) 8 (NF + 32) ->
    exists R0', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistSym2b.ds_R2) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R0' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbIn6aW.pcb_innull) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32)
                /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [17; 24; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q).
  Proof using C FP.
    intros M0 R0 G10 G9 C472.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    destruct (ds_ret2_null RNG M0 R0 FA NF G9 G10 ltac:(lia) ltac:(lia) C472 (fp_frame472 v RNG FP C))
      as (R' & MS & Q17 & _ & FR).
    exists R'. split; [exact MS|]. split; [exact Q17 | exact FR].
  Qed.

  (* at ds_E (both): the state after DROPBITS; here by value in a0 (val is its upper half), a1 = op, a2 = op & 64,
     a7 = the address of next, t3 = 2 *)
  Definition dsE_post (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (h : Z) (w3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) (R1 : bvmap 5 word)
             (M1 : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(NF + 32, 8)] M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b w3) I0 M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S w3 R1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistSym1a.here32 h) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op h) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op h) 64)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w3 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) < 64
    /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w3)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w3) + j) < 256)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.is_linkop (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op h) = false /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DISTS 15 h = true.

  Lemma ds_sym : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (ext : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIXL v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.tab_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DISTS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ext = true ->
    ext <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.cext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenTabp.ib_cofs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) < 64 ->
    (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
               0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + j) < 256) ->
    snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.ib_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) = [] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_i b)) < 2 ^ 31 ->
    (exists w1 R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_Dist0p.dist_rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_leave) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.lxA_leave_post v b w1 M R1 M1)
    \/ (exists h w3 R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_Dist0p.dist_rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_Dist0p.dist_tail h w3
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistSym2a.ds_E) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ dsE_post b I0 h w3 M R1 M1).
  Proof using C FP.
    intros b I0 R M ext HM HF HV G17 G28 Hm CL Hlf T Hext Hcofs Hh Hb Hin Hn Hz.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). pose proof (bx_d_fN v C) as DfN.
    unfold IB_SAVE, IB_NFR in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    pose proof (ds_first v C RNG FP b I0 R M ext HM HF HV G17 G28 Hm CL T Hext Hcofs Hh Hb Hin) as L1.
    destruct (DECODE1 (is_distcode (w_s (b_w b))) (is_distbits (w_s (b_w b))) (b_w b)) as [h1 w1 | w1 | rc w1] eqn:E1;
      [| | contradiction].
    2:{ (* no input at the first level *)
      left. destruct L1 as (R1 & M1 & MS1 & MF1 & AO1 & HM1 & HF1 & Hz1 & Q400 & Q10 & Q11 & Q1).
      destruct (ib_in_null_at v C RNG FP ds_R b w1 I0 R1 M1 ds_R_ret ds_ret_null_at HM1 HF1 Hz1 Q400 Q10 Q11 Q1 Hn Hz)
        as (R2 & M2 & MS2 & MF2 & P2).
      exists w1, R2, M2. split; [exact (rest_leave1 (b_w b) w1 E1)|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      unfold lxA_leave_post.
      split; [exact (ib_mframe_trans v _ _ _ MF1 MF2) | exact P2]. }
    destruct L1 as (R1 & M1 & MS1 & MF1 & AO1 & HM1 & HF1 & HV1 & Q17 & Q28 & Q22 & Q18 & Q10 & Q26 & Q19 & Q20 & Q400 & Es
                    & Ec & Ep & El & Hh1 & Hb1 & Eh1 & Hcb1 & Hin1).
    pose proof HV1 as (V26' & V18' & V21'). pose proof HF1 as (F2' & F8' & F9' & F23' & F3' & F4').
    pose proof (tab1_facts DISTS _ _ ext (ir_hold (w_r w1)) T ltac:(lia)) as X1. cbv zeta in X1.
    rewrite <- Eh1 in X1. destruct X1 as (Ix1 & Rdb1 & Bcb1 & Cases).
    assert (Hh64' : 0 <= ir_hold (w_r w1) < 2 ^ 64)
      by (assert (2 ^ ir_bits (w_r w1) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
    pose proof (code_bits_range h1) as Rb1. pose proof (code_val_range h1) as Rv1. pose proof (code_op_range h1) as Ro1.
    pose proof (bm_fr _ _ _ _ HM1) as Hfr1. pose proof (bm_sh _ _ _ _ HM1) as (_ & _ & ZS1 & _).
    cbn [b_w bset_w] in HM1 |- *.
    assert (Hcofs1 : ib_cofs (is_distcode (w_s w1))) by (rewrite Es; exact Hcofs).
    assert (Hm1 : is_mode (w_s w1) = LEN) by (rewrite Es; exact Hm).
    destruct (bm_tabs _ _ _ _ HM1 Hm1) as (_ & C112S & _ & _ & _). cbn [b_w bset_w] in C112S. rewrite Es in C112S.
    destruct (iba_tab_cells v C (w_s w1) M1 _ (bm_rod _ _ _ _ HM1) (bm_arrs _ _ _ _ HM1) Hcofs1) as (TAB1 & _ & TA0 & TAn).
    destruct (iba_tab_sh v C RNG M1 _ FP (bm_sh _ _ _ _ HM1) Hcofs1 ltac:(rewrite Es; lia)) as (AmA & ZA & RA & RAsh).
    rewrite Es in TAB1, TA0, TAn, AmA, ZA, RA, RAsh.
    destruct (Z.eqb_spec (Z.land (code_op h1) 240) 0) as [L|L].
    - (* ===== a link (op <= 15): the second level ===== *)
      pose proof (link_op_lt16 h1 L) as L16.
      destruct Cases as [(Cop & TM) | (Op1 & Ob & SUB)].
      { exfalso. apply term_ok_DISTS in TM. destruct TM as (_ & [(O & _) | (O & _)]); [lia | exact (land64_240 _ O L)]. }
      assert (L2b : forall h', 0 <= h' ->
                      0 <= ls_idx2 h1 h' < cext (is_distcode (w_s (b_w b)))
                      /\ code_bits h1 + code_bits (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b))) (ls_idx2 h1 h'))
                         <= 15).
      { intros h' Hh'. destruct (SUB h' Hh') as (J1 & _ & J3). pose proof (term_ok_bits _ _ _ J3). lia. }
      pose proof (ds_second v C RNG FP (bset_w b w1) I0 R1 M1 h1 (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b))))
                    HM1 HF1 HV1 Q17 Q28 Q22 Q10 Q26 Q19 Q20 Q400
                    ltac:(cbn [b_w bset_w]; rewrite El; exact Hlf)
                    ltac:(cbn [b_w bset_w]; exact Hm1) ltac:(cbn [b_w bset_w]; exact Hcofs1)
                    ltac:(cbn [b_w bset_w]; rewrite Es; exact Eh1) ltac:(cbn [b_w bset_w]; rewrite Es; lia)
                    ltac:(lia) ltac:(lia) ltac:(cbn [b_w bset_w]; rewrite Es; exact L2b) Hh1
                    ltac:(cbn [b_w bset_w]; lia) Hin1) as L2.
      cbn [b_w bset_w] in L2. rewrite Es in L2.
      destruct (DECODE2 (is_distcode (w_s (b_w b))) h1 w1) as [h2 w2 | w2 | rc w2] eqn:E2; [| | contradiction].
      2:{ (* no input at the second level *)
        left. destruct L2 as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & Hz2 & Q400' & Q10' & Q11 & Q1).
        destruct (ib_in_null_at v C RNG FP ds_R2 b w2 I0 R2 M2 ds_R2_ret ds_ret2_null_at HM2 HF2 Hz2 Q400' Q10' Q11 Q1
                    Hn Hz)
          as (R3 & M3 & MS3 & MF3 & P3).
        exists w2, R3, M3. split; [exact (rest_leave2 (b_w b) h1 w1 w2 E1 L E2)|].
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
        unfold lxA_leave_post.
        split; [exact (ib_mframe_trans v _ _ _ MF1 (ib_mframe_trans v _ _ _ MF2 MF3)) | exact P3]. }
      right.
      destruct L2 as (R2 & M2 & MS2 & MF2 & AO2 & HM2 & HF2 & HV2 & Q17' & Q28' & Q19' & Q10' & Q12' & Q400' & Es2 & Ec2
                      & Ep2 & El2
                      & Hh2 & Hb2 & Eh2 & Hcb2 & Hin2).
      destruct (SUB (ir_hold (w_r w2)) ltac:(lia)) as (_ & NL2 & TM2). rewrite <- Eh2 in NL2, TM2.
      pose proof (code_bits_range h2) as Rb2. pose proof (code_val_range h2) as Rv2. pose proof (code_op_range h2) as Ro2.
      destruct (L2b (ir_hold (w_r w2)) ltac:(lia)) as (Ix2 & Bs2).
      pose proof HV2 as (V26'' & V18'' & V21''). pose proof HF2 as (F2'' & F8'' & F9'' & F23'' & F3'' & F4'').
      cbn [b_w bset_w] in HM2.
      assert (Hh64'' : 0 <= ir_hold (w_r w2) < 2 ^ 64)
        by (assert (2 ^ ir_bits (w_r w2) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia); lia).
      destruct (ds_end2 M2 R2 (ls_idx2 h1 (ir_hold (w_r w2))) h1 (ir_hold (w_r w2)) (ir_bits (w_r w2))
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  ltac:(rewrite <- Eh2; exact Q10') ltac:(rewrite <- Eh2; exact Q12') Q19' V26'' V18'' Hh64''
                  ltac:(lia) ltac:(rewrite <- Eh2; lia))
        as (R3 & MS3 & R3_25 & R3_21 & R3_11 & R3_12 & R3_13 & FR3).
      rewrite <- Eh2 in R3_25, R3_21, R3_11, R3_12.
      set (w3 := lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2)).
      exists h2, w3, R3, M2.
      split; [exact (rest_link (b_w b) h1 w1 h2 w2 E1 L E2)|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3))|].
      unfold dsE_post.
      split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
      split; [exact (agree_out_trans _ _ _ _ AO1 AO2)|].
      split; [exact (ibmem_drop b _ _ I0 M2 (ibmem_drop b w2 _ I0 M2 HM2))|].
      split; [unfold IBFIX; rewrite !FR3 by reflexivity; exact HF2|].
      split.
      { unfold IBVARS3S, w3, lsym_drop. cbn [w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        split; [exact R3_25|]. split; [exact R3_21|].
        rewrite FR3 by reflexivity. exact V21''. }
      split; [rewrite FR3 by reflexivity; exact Q17'|]. split; [rewrite FR3 by reflexivity; exact Q28'|].
      split; [rewrite FR3 by reflexivity; exact Q10'|].
      split; [exact R3_11|]. split; [exact R3_12|]. split; [exact Q400'|].
      split; [unfold w3, lsym_drop; cbn [w_s wset_r]; rewrite Es2; reflexivity|].
      split; [unfold w3, lsym_drop; cbn [w_c wset_r]; rewrite Ec2, Ec; reflexivity|].
      split; [unfold w3, lsym_drop; cbn [w_r wset_r irset_bits irset_hold ir_put]; rewrite Ep2, Ep; reflexivity|].
      split; [unfold w3, lsym_drop; cbn [w_r wset_r irset_bits irset_hold ir_left]; rewrite El2, El; reflexivity|].
      split.
      { unfold w3, lsym_drop. cbn [w_r wset_r irset_bits irset_hold ir_hold ir_bits].
        rewrite !Z.shiftr_div_pow2 by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia.
        rewrite Z.div_div by (first [lia | apply Z.pow_pos_nonneg; lia]). rewrite <- Z.pow_add_r by lia.
        replace (ir_bits (w_r w2) - code_bits h1 - code_bits h2) with (ir_bits (w_r w2) - (code_bits h1 + code_bits h2))
          by lia.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym5p.drop_lt _ _ _ Hh2). lia. }
      split.
      { unfold w3, lsym_drop. cbn [w_r wset_r irset_bits irset_hold ir_bits].
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1)) by lia.
        rewrite (wrap32_id (ir_bits (w_r w2) - code_bits h1 - code_bits h2)) by lia. lia. }
      split; [unfold w3, lsym_drop; cbn [w_r w_c wset_r irset_bits irset_hold ir_have ir_next]; exact Hin2|].
      split; [exact NL2 | apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym5p.term_ok_mono _ (15 - is_distbits (w_s (b_w b)))); [lia | exact TM2]].
    - (* ===== not a link (op >= 16) ===== *)
      assert (Lop : 16 <= code_op h1).
      { destruct (Z_lt_le_dec (code_op h1) 16) as [Lt|Ge]; [|exact Ge].
        exfalso. apply L. apply land240_small. lia. }
      destruct Cases as [(_ & TM1) | (Op1 & _)]; [|exfalso; lia].
      right.
      destruct (ds_term M1 R1 FA S (ib_codeptr v (is_distcode (w_s (b_w b)))) (cext (is_distcode (w_s (b_w b))))
                  (BITSv (ir_hold (w_r w1)) (is_distbits (w_s (b_w b)))) (ir_hold (w_r w1)) (ir_bits (w_r w1))
                  (cat (is_codes (w_s (b_w b))) (is_distcode (w_s (b_w b)))) RNG
                  F9' ltac:(rewrite <- Eh1; exact Q10) ltac:(rewrite <- Eh1; exact Q26) ltac:(rewrite <- Eh1; exact Q19)
                  V26' V18' Q20 F23' Q22
                  ltac:(lia) ltac:(lia) TA0 TAn ltac:(lia) Hh64' ltac:(rewrite <- Eh1; lia)
                  Am_S AmA ZS1 ZA TAB1 ltac:(fsl Hfr1) C112S
                  (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) RA RAsh ltac:(rewrite <- Eh1; exact Lop))
        as (R2 & MS2 & R2_25 & R2_21 & R2_11 & R2_12 & R2_13 & FR2).
      rewrite <- Eh1 in R2_25, R2_21, R2_11, R2_12.
      exists h1, (lsym_drop (code_bits h1) w1), R2, M1.
      split; [exact (rest_term (b_w b) h1 w1 E1 L)|].
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      unfold dsE_post.
      split; [exact MF1|]. split; [exact AO1|].
      split; [exact (ibmem_drop b w1 _ I0 M1 HM1)|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS3S. cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_hold ir_bits ir_have].
        rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
        split; [exact R2_25|]. split; [exact R2_21|]. rewrite FR2 by reflexivity. exact V21'. }
      split; [rewrite FR2 by reflexivity; exact Q17|]. split; [rewrite FR2 by reflexivity; exact Q28|].
      split; [rewrite FR2 by reflexivity; exact Q10|].
      split; [exact R2_11|]. split; [exact R2_12|]. split; [exact Q400|].
      split; [cbn [lsym_drop w_s wset_r]; exact Es|].
      split; [cbn [lsym_drop w_c wset_r]; exact Ec|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_put]; exact Ep|].
      split; [cbn [lsym_drop w_r wset_r irset_bits irset_hold ir_left]; exact El|].
      cbn [lsym_drop w_r w_c w_s wset_r irset_bits irset_hold ir_hold ir_bits ir_have ir_next].
      rewrite Z.shiftr_div_pow2 by lia. rewrite wrap32_id by lia.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym5p.drop_lt _ _ _ Hh1 (conj (proj1 (code_bits_range h1)) Hcb1))|].
      split; [lia|]. split; [exact Hin1|].
      split; [apply is_linkop_false; lia|].
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP.IbA_LenSym5p.term_ok_mono _ (is_distbits (w_s (b_w b)))); [lia | exact TM1].
  Qed.
End Sym.
End FXG.
