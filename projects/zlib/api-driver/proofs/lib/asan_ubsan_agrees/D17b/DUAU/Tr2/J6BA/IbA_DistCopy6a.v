(*            (shared C5               , rules                ):                                    ,                 11-15 text                                 (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b1 (                ), seat of             ,             the both twin (ASan + UBSan) of                        no
   machine step of its own; DKH, dk_post, dk_rest and dk_trip_left are RE-STATED in words over       's both walks
   (IbA_DistCopy1a's dk_enter / dk_go / dk_pathA / dk_pathB) and my IbA_DistCopy4a.dk_tail; ibmem_bput_self keeps
   the template's words. What the both loop does differently:
   - THE LOOP's CUT POINT IS MATCH's HEAD dk_M (+ 0x227c), not dk_H: the both trip's end jumps back to dk_M, which
     reloads put from its frame cell. So DKH is what the loop keeps AT dk_M, and a trip starts with dk_enter;
   - DKH's fields (the same facts as IbA_DistSa's both dkc_pre): put and left are NOT in registers: put is IBMEM's
     own cell FA + 328 (bm_put), left its frame cell FA + 376 (dkh_left); the in() pointer is not in a register
     (dkh_cp DROPPED); a7 (x17) = the address of next, t3 (x28) = 2; s2 (x18) = &offset, s4 (x20) = its shadow
     address; the shadow address of &length is the frame cell FA + 272 (the template: s4 and frame 336);
   - a trip with room: left is READ (dk_go stores nothing); the path run stores length - cp AND left - cp (      's
     dkp_mem), IBMEM kept by b3's ibmem_lenst and ibmem_f400; then the bytes and the trip's end (which stores put).
   dk_post: back at dk_M with DKH, or at the dispatch with ib_arm_post's BOk facts (left's cell FA + 376). *)
(* ZIB_A, arm group LEN (g-residue,           ): one trip of MATCH's copy loop with room left, over the walk's relation
   on the dsl ASan image (the twin of                    ). From the trip's head dk_H (s6 = left, a1 = put): frame 400
   := left (IbA_DistCopy1a.dk_go), path A or B (dk_pathA / dk_pathB: length := length - cp, IbWin6a.ibmem_lenst), then
   the byte loop and the trip's end (dk_rest, over IbA_DistCopy4a.dk_tail). DKH is what the loop keeps at dk_H (s4 and
   s9 are reloaded by the distance decode, so IBFIX holds); dk_post is what a trip gives.
   zlib 1.4 (G, subagent of           ,           ): at dk_H s3 (x19) = left and a2 (x12) = put (dkh_put); s10 (x26)
   is the in() pointer; the other registers are IbA_Sto6a.IBVARS3S; s4 (x20) holds the shadow address of
   state->length (dkh_s4; 1.3.1: a frame slot). dk_go writes left to frame 392. A trip's end stores no put (it stays
   in a2); when length reaches 0 the dispatch's rejoin has written left to frame 392, and dk_post gives that cell
   (IbCtx6a.ib_arm_post's BOk asks it at 1.4). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbWin6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Sto6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistCopy5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac pickr k :=
  lazymatch k with
  | 0 => left | 1 => right; left | 2 => right; right; left | 3 => do 3 right; left | 4 => do 4 right; left
  | 5 => do 5 right; left | 6 => do 6 right; left | 7 => do 7 right
  end.
Local Ltac mfr k :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.ib_mframe_w; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; [lia | lia | intros ? ?; pickr k; lia].
Local Ltac fsl Hfr :=
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbLib6a.ib_fslot _ _); [exact Hfr | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_fslots; cbn [In]; repeat (first [left; reflexivity | right])].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Trip.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_WN v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_CP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v). Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v).

  (** at MATCH's head dk_M (both: the loop's cut point) *)
  Record DKH (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop := DKHI {
    dkh_mem : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M;
    dkh_fix : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R;
    dkh_a7 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32);
    dkh_t3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2;
    dkh_vars : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R;
    dkh_left : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)));
    dkh_lenc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)));
    dkh_offc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 112) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_offset (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)));
    dkh_s2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 112);
    dkh_s4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3 + 2147450880);
    dkh_f272 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880);
    dkh_di : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy5a.DI v b }.

  (** what a trip from dk_M gives when the model goes on (b2 = the trip's state) *)
  Definition dk_post (b b2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (M : word -> option byte) (R' : bvmap 5 word) (M' : word -> option byte)
             (pc' : Z) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)) < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)) <> 0 -> pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy1a.dk_M /\ exists I2, DKH b2 I2 R' M')
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)) = 0 -> pc' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp /\ (exists I2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b2 I2 M') /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2) R'
                                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2) R'
                                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b2)))).

  Lemma ibmem_bput_self : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)))) I0 M.
  Proof. intros b I0 M HM. rewrite bput_id. exact HM. Qed.

  (** after a path (length - cp and left - cp stored, IBMEM of dk_w1's state up to the put p0 its cell holds): the
      byte loop and the trip's end *)
  Lemma dk_rest : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (p0 I0 : Z) (R : bvmap 5 word) (M : word -> option byte) (from cp dp dn : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bput (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy4a.dk_w1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) cp)) p0) I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (NF + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Sto6a.IBVARS3S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy5a.DI v b ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dp - dn) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 112) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) - cp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 112) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_offset (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) - cp) ->
    0 <= dp < 2 ^ 31 -> 0 <= dn < 2 ^ 31 -> from = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) + (dp - dn) ->
    1 <= cp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> cp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) -> 0 <= from ->
    from + cp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy1a.dk_L) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ dk_post b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy5a.mct_w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b) from cp)) M R' M' pc'.
  Proof using C FP.
    intros b p0 I0 R M from cp dp dn HM HF H17 H28 HV HD G10 G22 G12 G13 G20 C92 C96 C272 CL Hdp Hdn Ef Hc Hcl
      Hf Hfw.
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DSW : S + 7176 <= W \/ W + WN <= S) by exact (bx_d_SW v C).
    destruct (dk_tail v C RNG FP b p0 I0 R M from cp dp dn HM (IBFIX_L v R HF) HV G10 G22 G12 G13 H28 CL C272 C92
                Hdp Hdn Ef Hc ltac:(lia) D4 Hf ltac:(lia) ltac:(lia) ltac:(lia) D10 D11)
      as (R1 & M1 & pc1 & MS1 & MF1 & AO1 & HM1 & HF1 & HV1 & R1_18 & CL1 & FR1 & Pm & Pd).
    destruct (di_mct v b from cp HD Hc Hcl Hf Hfw) as (DI2 & El2).
    assert (Dj : forall a n, (FA <= a /\ a + n <= FA + 328) \/ (FA + 336 <= a /\ a + n <= bc_sp v)
                             \/ (S <= a /\ a + n <= S + 7176) ->
                 disj_franges [(W + ir_put (w_r (b_w b)), cp); (FA + 328, 8)] a n).
    { intros a n H x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
      - assert (Hw : W <= x < W + WN) by lia.
        pose proof (proj1 (proj2 (bx_d_sW v C x Hw))) as Hn. lia.
      - lia. }
    assert (C92' : cell s6a_segs M1 (S + 108) 4 (is_length (w_s (b_w b)) - cp))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; right; right; cbn; lia | lia | cbn; lia | exact C92]).
    assert (C96' : cell s6a_segs M1 (S + 112) 4 (is_offset (w_s (b_w b))))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; right; right; cbn; lia | lia | cbn; lia | exact C96]).
    assert (C272' : cell s6a_segs M1 (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880))
      by (eapply cell_agree_out; [exact AO1 | apply Dj; left; cbn; lia | lia | cbn; lia | exact C272]).
    assert (R1_20 : getr R1 20 = zw ((S + 112) / 2 ^ 3 + 2147450880)) by (rewrite FR1 by reflexivity; exact G20).
    assert (HF1' : IBFIX v R1) by (unfold IBFIX; rewrite !FR1 by reflexivity; exact HF).
    assert (R1_17 : getr R1 17 = zw (NF + 32)) by (rewrite FR1 by reflexivity; exact H17).
    assert (R1_28 : getr R1 28 = zw 2) by (rewrite FR1 by reflexivity; exact H28).
    exists R1, M1, pc1. split; [exact MS1|].
    split; [exact MF1|].
    split; [rewrite El2; lia|].
    split.
    - intros NZ. rewrite El2 in NZ. rewrite (Pm NZ). split; [reflexivity|]. exists I0.
      apply DKHI; [exact HM1 | exact HF1' | exact R1_17 | exact R1_28 | exact HV1 | exact CL1
                  | rewrite El2; exact C92' | exact C96' | exact R1_18 | exact R1_20 | exact C272' |].
      split; [rewrite El2; lia | exact DI2].
    - intros Z0. rewrite El2 in Z0. rewrite (Pd Z0). split; [reflexivity|].
      split; [exists I0; exact HM1|].
      split; [split; [exact HF1' | split; [exact R1_17 | exact R1_28]]|].
      split; [|exact CL1].
      unfold IBVARS. cbv zeta. cbn [b_w bset_w]. exact HV1.
  Qed.

  (** a trip with room left (both: from MATCH's head) *)
  Lemma dk_trip_left : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    DKH b I0 R M -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistCopy1a.dk_M) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ dk_post b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.match_copy_trip (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b))) M R' M' pc'.
  Proof using C FP.
    intros b I0 R M [HM HF H17 H28 HV CL C92 C96 G18 G20 C272 HD] Hl.
    pose proof HD as (HL & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & D11 & D12 & D13 & D14).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (W47 : W + WN <= 2 ^ 47) by (clear - Am_W CW1; unfold amem_rng, SHB, HIGHMEM_LO in Am_W; lia).
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (AmF : amem_rng FA 504) by (clear - Am_F Fa1 Fa2; unfold amem_rng in *; lia).
    assert (DSF : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    assert (Ho : is_offset (w_s (b_w b)) <= is_wsize (w_s (b_w b))) by (destruct (_ <? _); lia).
    pose proof (bm_wsize _ _ _ _ HM) as Cws.
    pose proof (bm_put _ _ _ _ HM) as Cput.
    pose proof (bm_fr _ _ _ _ HM) as Hfr. pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    (* put from its cell, then left <> 0 (read from its cell) *)
    destruct (dk_enter RNG M R FA (W + ir_put (w_r (b_w b))) F9 ltac:(lia) ltac:(lia) Cput (fp_frame472 v RNG FP C))
      as (R0 & MS0 & R0_19 & FR0).
    destruct (dk_go RNG M R0 FA (ir_left (w_r (b_w b))) ltac:(rewrite FR0 by reflexivity; exact F9) ltac:(lia)
                ltac:(lia) CL (fp_frame472 v RNG FP C))
      as (R1 & MS1 & R1_10 & FR1).
    assert (K : forall q, reg_in q [10; 19]%bv = false -> getr R1 q = getr R q).
    { intros q Hq. rewrite (FR1 q) by (eapply reg_in_sub; [| exact Hq]; reflexivity).
      apply FR0. eapply reg_in_sub; [| exact Hq]. reflexivity. }
    assert (R1_19 : getr R1 19 = zw (W + ir_put (w_r (b_w b)))) by (rewrite FR1 by reflexivity; exact R0_19).
    assert (HF1 : IBFIX v R1) by (unfold IBFIX; rewrite !K by reflexivity; exact HF).
    assert (R1_17 : getr R1 17 = zw (NF + 32)) by (rewrite K by reflexivity; exact H17).
    assert (R1_28 : getr R1 28 = zw 2) by (rewrite K by reflexivity; exact H28).
    assert (R1_18 : getr R1 18 = zw (S + 112)) by (rewrite K by reflexivity; exact G18).
    assert (R1_20 : getr R1 20 = zw ((S + 112) / 2 ^ 3 + 2147450880)) by (rewrite K by reflexivity; exact G20).
    assert (HV1 : IBVARS3S (b_w b) R1) by (unfold IBVARS3S; rewrite !K by reflexivity; exact HV).
    pose proof HF1 as (F2' & F8' & F9' & F23' & F3' & F4').
    assert (W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None)
      by (intros x Hx; apply (bm_map_S _ _ _ _ HM); lia).
    assert (W376 : forall x : word, FA + 376 <= bv_unsigned x < FA + 384 -> M x <> None)
      by (intros x Hx; apply (bm_map_f _ _ _ _ HM); lia).
    destruct (mct_cases v b HD Hl) as [(A & EA) | (B & EB)].
    - (* path A: from = put + (wsize - offset) *)
      rewrite EA.
      set (cp := Z.min (ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))))
                       (is_length (w_s (b_w b)))) in *.
      assert (Hcp : 1 <= cp <= ir_left (w_r (b_w b)) - (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))
                    /\ cp <= is_length (w_s (b_w b))) by (subst cp; lia).
      destruct (dk_pathA M R1 FA S (W + ir_put (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) (ir_left (w_r (b_w b))) RNG
                  F9' R1_19 R1_18 R1_20 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF Am_S AmF ZS ltac:(fsl Hfr) ltac:(fsl Hfr) CL C272 ltac:(fsl Hfr)
                  Cws C96 C92 W92 W376 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) A)
        as (R2 & MS2 & R2_10 & R2_12 & R2_13 & FR2).
      fold cp in MS2, R2_13. unfold dkp_mem in MS2.
      pose proof (ibmem_lenst v C b (dk_w1 (b_w b) cp) I0 M (is_length (w_s (b_w b)) - cp) HM
                    eq_refl eq_refl eq_refl eq_refl eq_refl) as HMa.
      pose proof (ibmem_f400 v _ I0 _ (ir_left (w_r (b_w b)) - cp) C HMa) as HM2.
      set (Ma := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
      set (M2 := wbytes Ma (zw (FA + 376)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b)) - cp))) in *.
      assert (Cw2 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> (a + Z.of_nat n <= FA + 376 \/ FA + 384 <= a) ->
                    cell s6a_segs M2 a n vv).
      { intros a n vv Hc' H1 H2 H3 H4. subst M2 Ma.
        apply cell_write_other; [apply cell_write_other; [exact Hc' | ..] | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      assert (MF2 : ib_mframe v M M2)
        by (apply (ib_mframe_trans v M Ma M2); [subst Ma; mfr 3 | subst M2; mfr 0]).
      destruct (dk_rest b _ I0 R2 M2
                  (ir_put (w_r (b_w b)) + (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b)))) cp
                  (is_wsize (w_s (b_w b)) - is_offset (w_s (b_w b))) 0
                  (ibmem_bput_self _ I0 M2 HM2)
                  ltac:(unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1)
                  ltac:(rewrite FR2 by reflexivity; exact R1_17)
                  ltac:(rewrite FR2 by reflexivity; exact R1_28)
                  ltac:(unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV1)
                  HD R2_10 ltac:(rewrite FR2 by reflexivity; exact R1_19)
                  ltac:(rewrite Z.sub_0_r; exact R2_12) R2_13
                  ltac:(rewrite FR2 by reflexivity; exact R1_20)
                  ltac:(subst M2 Ma; apply cell_write_other; [apply cell_write_same; lia | ..];
                        rewrite ?length_Z_to_le_bytes; lia)
                  ltac:(apply Cw2; [exact C96 | lia | cbn; lia | cbn; lia | cbn; lia])
                  ltac:(apply Cw2; [exact C272 | lia | cbn; lia | cbn; lia | cbn; lia])
                  ltac:(subst M2; apply cell_write_same; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R3 & M3 & pc3 & MS3 & MF3 & Post).
      exists R3, M3, pc3.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0
                       (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)))|].
      split; [exact (ib_mframe_trans v _ _ _ MF2 MF3) | exact Post].
    - (* path B: from = put - offset *)
      rewrite EB.
      set (cp := Z.min (ir_left (w_r (b_w b))) (is_length (w_s (b_w b)))) in *.
      assert (Hcp : 1 <= cp <= ir_left (w_r (b_w b)) /\ cp <= is_length (w_s (b_w b))) by (subst cp; lia).
      destruct (dk_pathB M R1 FA S (W + ir_put (w_r (b_w b))) (is_wsize (w_s (b_w b))) (is_offset (w_s (b_w b)))
                  (is_length (w_s (b_w b))) (ir_left (w_r (b_w b))) RNG
                  F9' R1_19 R1_18 R1_20 ltac:(lia) ltac:(lia) CS3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                  DSF Am_S AmF ZS ltac:(fsl Hfr) ltac:(fsl Hfr) CL C272 ltac:(fsl Hfr)
                  Cws C96 C92 W92 W376 (fp_frame472 v RNG FP C) (fp_S v RNG FP) (fp_shS v RNG FP C) B ltac:(lia))
        as (R2 & MS2 & R2_10 & R2_12 & R2_13 & FR2).
      fold cp in MS2, R2_13. unfold dkp_mem in MS2.
      pose proof (ibmem_lenst v C b (dk_w1 (b_w b) cp) I0 M (is_length (w_s (b_w b)) - cp) HM
                    eq_refl eq_refl eq_refl eq_refl eq_refl) as HMa.
      pose proof (ibmem_f400 v _ I0 _ (ir_left (w_r (b_w b)) - cp) C HMa) as HM2.
      set (Ma := wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (is_length (w_s (b_w b)) - cp))) in *.
      set (M2 := wbytes Ma (zw (FA + 376)) (Z_to_le_bytes 8 (ir_left (w_r (b_w b)) - cp))) in *.
      assert (Cw2 : forall a n vv, cell s6a_segs M a n vv -> 0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
                    (a + Z.of_nat n <= S + 108 \/ S + 112 <= a) -> (a + Z.of_nat n <= FA + 376 \/ FA + 384 <= a) ->
                    cell s6a_segs M2 a n vv).
      { intros a n vv Hc' H1 H2 H3 H4. subst M2 Ma.
        apply cell_write_other; [apply cell_write_other; [exact Hc' | ..] | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      assert (MF2 : ib_mframe v M M2)
        by (apply (ib_mframe_trans v M Ma M2); [subst Ma; mfr 3 | subst M2; mfr 0]).
      destruct (dk_rest b _ I0 R2 M2 (ir_put (w_r (b_w b)) - is_offset (w_s (b_w b))) cp 0 (is_offset (w_s (b_w b)))
                  (ibmem_bput_self _ I0 M2 HM2)
                  ltac:(unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1)
                  ltac:(rewrite FR2 by reflexivity; exact R1_17)
                  ltac:(rewrite FR2 by reflexivity; exact R1_28)
                  ltac:(unfold IBVARS3S; rewrite !FR2 by reflexivity; exact HV1)
                  HD R2_10 ltac:(rewrite FR2 by reflexivity; exact R1_19)
                  ltac:(rewrite Z.sub_0_l; exact R2_12) R2_13
                  ltac:(rewrite FR2 by reflexivity; exact R1_20)
                  ltac:(subst M2 Ma; apply cell_write_other; [apply cell_write_same; lia | ..];
                        rewrite ?length_Z_to_le_bytes; lia)
                  ltac:(apply Cw2; [exact C96 | lia | cbn; lia | cbn; lia | cbn; lia])
                  ltac:(apply Cw2; [exact C272 | lia | cbn; lia | cbn; lia | cbn; lia])
                  ltac:(subst M2; apply cell_write_same; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (R3 & M3 & pc3 & MS3 & MF3 & Post).
      exists R3, M3, pc3.
      split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS0
                       (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)))|].
      split; [exact (ib_mframe_trans v _ _ _ MF2 MF3) | exact Post].
  Qed.
End Trip.
End FXG.
