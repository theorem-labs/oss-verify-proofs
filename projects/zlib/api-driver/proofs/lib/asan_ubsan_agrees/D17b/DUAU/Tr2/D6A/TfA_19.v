From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill
  RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1w. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require SymSplitF6a.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.LiaTuning.zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* a shadow byte by sh_rd, a tree entry through the function environment, else BtTac6a's (cells / cell) *)
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 128).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.
(* a shadow byte of a range whose shadow rng fact is in the context, in one step with a cleared division lia;
   the hook above stays the fallback *)
Lemma tf_acc_sh : forall lo n x, rng RNG (lo / 2 ^ 3 + 2147450880) ((lo + n - 1) / 2 ^ 3 - lo / 2 ^ 3 + 1) ->
  lo <= x < lo + n -> acc_in RNG (zw (x / 2 ^ 3 + 2147450880), 1%nat).
Proof using.
  intros lo n x H Hx. eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | clear - Hx; Z.div_mod_to_equations; lia].
Qed.
Local Ltac tf_acc_old :=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with |- acc_in _ (zw (?X / 2 ^ 3 + 2147450880), 1%nat) =>
            match goal with H : rng RNG (?lo / 2 ^ 3 + 2147450880) ((?lo + ?n - 1) / 2 ^ 3 - ?lo / 2 ^ 3 + 1) |- _ =>
              solve [apply (tf_acc_sh lo n X H); lia] end end
        | tf_acc_old ].

Local Ltac side_closer :=
  try solve [ intros; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF]; symex_read_auto
            | cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 strm, 38 data_type mod 2 ^ 32 *)
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 34); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880);
   (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912)); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2047)); (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2750));
   (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
(* the run opened: its six asserts left as goals 1-6, closed one sentence each *)
Local Ltac run_open C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- context [mstepsF _ _ _ _] => idtac
  | |- _ => side_closer
  end.
(* open an FI memory: the state's cells and bounds, its zero shadow, the footprint's ranges *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).

(* the dynamic arm's registers: S, last, the shadow base, &opt_len, S + 2047, the frame, &bi_valid, its shadow byte's
   address, max_blindex, 0xffff; the both image: then &bi_buf, &pending_buf, &pending (a1, a2, a3) *)
Definition DK (R : bvmap 5 word) (mb : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5912)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2047) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5940)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5940) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 65535 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5936) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40).
Definition DKP : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5912));
   (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2047)); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36); (10, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5940));
   (16, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5940)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880)); (15, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 41); (5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 65535); (11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 5936)); (12, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 16)); (13, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 40))].
Definition DR1 (R : bvmap 5 word) (mb : Z) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  DK R mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2750) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X).
Definition DR2 (R : bvmap 5 word) (mb lm dm : Z) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  DK R mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (dm + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lm + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X).

Definition dC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrAU.f__tr_flush_block + 0xa90)); (addr! (AddrAU.f__tr_flush_block + 0xc5c))] [].
(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 PB, 38 pending, 39 bi_buf, 40 bi_valid, 41 mb,
   42 l_max_code, 43 d_max_code *)
Definition dVB2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 63); (39%nat, 65536); (40%nat, 17); (41%nat, 19); (42%nat, 573); (43%nat, 61)].

Local Ltac rund fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB2 in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dC fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
(* the run opened: its six asserts left as goals 1-6, closed one sentence each *)
Local Ltac rund_open fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB2 in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs dC fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac br_fwdW HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdW HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac rod_t2 HRC MS MP :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_t2 :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.
Local Ltac gr_t := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.

(* the run's end: FI over the forwarded state (its equation left as the one goal), the registers, the frame *)
Local Ltac d_fin HF0 HB HRC MS MP :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdW HB M;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|];
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t2 HRC MS MP | ag_t2 | gr_t ]
                 | split; [try unfold DK; try unfold TfA_3.KR; bt_regs_of HR Hfr | bt_fr_weak Hfr] ]
      end
  end.

(* the send's equations: the new bi_buf (BitsModel2.nb_eqm2), its two bytes, the flushed carry, bi_valid *)
Local Ltac modeq :=
  lazymatch goal with
  | |- ?A mod 2 ^ 16 = ?B mod 2 ^ 16 =>
      first [ reflexivity | f_equal; lia | rewrite <- (Z.mod_add B 1 (2 ^ 16)) by lia; f_equal; lia ]
  end.
Local Ltac nbt := unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | modeq].

Lemma carry_gen : forall ve v k b, 0 <= ve < 2 ^ 16 -> ve = v mod 2 ^ 16 -> k = Buf_size - b -> 0 <= k < 32 ->
  zaluw ALU_SRL ve k mod 2 ^ 16 = Z.shiftr (wrap16 v) (Buf_size - b).
Proof using .
  intros ve v k b Hve E Ek Hk. rewrite <- Ek. rewrite zaluw_srl_small by lia. rewrite wrap16_mod', <- E.
  rewrite Z.shiftr_div_pow2 by lia. apply Z.mod_small.
  assert (1 <= 2 ^ k) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; nia.
Qed.

Local Ltac carry_t :=
  rewrite ?szwrap32_small by lia; apply carry_gen;
  [ first [ lia | apply Z.mod_pos_bound; lia
          | change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia ]
  | first [ rewrite Z.mod_small by lia; lia | modeq
          | change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; modeq ]
  | unfold Buf_size; lia
  | lia ].

Local Ltac seq_close :=
  first [ reflexivity
        | lia
        | nbt
        | apply TfA_17.as2; [lia | lia | apply byte0_eq; nbt | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrAlign6a.byte1_eqA; nbt]
        | carry_t
        | rewrite ?szwrap32_small by lia; unfold Buf_size; lia ].

Local Ltac srl_ub :=
  lazymatch goal with
  | |- zaluw ALU_SRL ?v (Z.lxor ?b (-1)) = 0 =>
      let Hv := fresh "Hv" in
      assert (Hv : 0 <= v < 2 ^ 15)
        by first [ lia | rewrite Z.mod_small by lia; lia ];
      unfold zaluw; rewrite zw_srlw;
      replace ((Z.lxor b (-1)) mod 32) with (31 - b)
        by (rewrite Z.lxor_m1_r; unfold Z.lnot;
            replace (Z.pred (- b)) with (31 - b + (-1) * 32) by lia;
            rewrite Z.mod_add by lia; symmetry; apply Z.mod_small; lia);
      rewrite (Z.mod_small v (2 ^ 32)) by lia;
      rewrite Z.div_small
        by (split; [lia | apply (Z.lt_le_trans _ (2 ^ 15)); [lia | apply Z.pow_le_mono_r; lia]]);
      reflexivity
  end.

Local Ltac open_bits HF0 Hsc :=
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  pose proof (dsl_pending _ _ _ _ _ _ _ _ Hsc) as C40; pose proof (dsl_pending_buf _ _ _ _ _ _ _ _ Hsc) as C16;
  pose proof (dsl_bi_buf _ _ _ _ _ _ _ _ Hsc) as C5936; pose proof (dsl_bi_valid _ _ _ _ _ _ _ _ Hsc) as C5940;
  let HSZP := fresh "HSZP" in pose proof (TfA_1.fi_shzP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0) as HSZP;
  let HAP := fresh "HAP" in let HAPu := fresh "HAPu" in
  pose proof (tfa_amP HH) as HAP; pose proof HAP as HAPu; unfold amem_rng, SHB, HIGHMEM_LO in HAPu;
  let HRP := fresh "HRP" in let HPBL := fresh "HPBL" in pose proof (tfa_rP HH) as HRP; pose proof (tfa_pbl HH) as HPBL;
  let HRPd := fresh "HRPd" in
  assert (HRPd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
                   ((p_pending_buf p + PBL - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rPs HH)]).

(* +0x88c: send_bits(DYN_TREES << 1 + last, 3) *)
Lemma d1A : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5940) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5940) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw mb -> 0 <= mb <= 18 ->
  0 <= bufp < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL X 3 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x88c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xa90)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FIW m1 m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (Z.shiftl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.DYN_TREES 1 + last) 3) /\ DR1 R mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (Z.shiftl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.DYN_TREES 1 + last) 3)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 7; 11; 12; 13; 14; 17; 20; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X mb HF HK P22 P13 P16 P15 Hmb Hbufp HBI Hroom. pose proof HF as HF0. open_fi HF.
  destruct HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold DR1, sb_room in *.
  pose proof (ubt_pb1 _ _ (tfa_ub HH)) as HPB1.
  replace (Z.shiftl DYN_TREES 1 + last) with (last + 4) by (change (Z.shiftl DYN_TREES 1) with 4; lia).
  pose proof (sb_nb_range X (last + 4)) as Hnb.
  destruct (Z.le_gt_cases (ds_bi_valid X) 13) as [A1|A1].
  - assert (Ebv : ds_bi_valid (send_bits X (last + 4) 3) = ds_bi_valid X + 3)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rund_open 60%nat [true; false; false; false; false] [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0)]
      (TfA_4.KPA ++ [(10, EAdd (EVar 32) (ELit 5940)); (7, EVar 40);
                     (16, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)); (15, EVar 41)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; run_post).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; run_post).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    1: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    d_fin HF0 HB HRC MS MP. st_eq; rewrite ?szwrap32_small by lia; seq_close.
  - specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (last + 4) 3) = ds_bi_valid X + 3 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    rund_open 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false]
      [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 40)]
      (TfA_4.KPA ++ [(10, EAdd (EVar 32) (ELit 5940)); (7, EVar 40);
                     (16, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)); (15, EVar 41)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    30: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    29: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    28: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    27: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    26: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    25: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    24: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    23: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    22: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    21: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    20: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    19: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    18: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    46: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    45: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    44: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    43: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    42: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    41: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    40: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    39: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    38: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    37: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    36: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    35: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    34: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    33: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    32: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    31: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    30: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    29: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    28: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    27: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    26: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    25: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    24: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    23: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    22: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    21: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    20: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    19: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    18: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    1: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    d_fin HF0 HB HRC MS MP. st_eq; rewrite ?szwrap32_small by lia; seq_close.
Qed.

(* +0xa90: l_max_code, d_max_code; send_bits(lcodes - 257, 5) *)
Lemma d2A : forall regs m1 m X mb,
  FI m1 m X -> DR1 regs mb X -> 0 <= mb <= 18 -> 0 <= bufp < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL X 5 ->
  256 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X < 572 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code X < 60 ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xa90)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xc5c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FIW m1 m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X + 1 - 257) 5)
    /\ DR2 R mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_d_max_code X) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_l_max_code X + 1 - 257) 5)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [6; 7; 14; 17; 19; 20; 21; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X mb HF H1 Hmb Hbufp HBI Hroom Hl Hd. pose proof HF as HF0. open_fi HF.
  destruct H1 as ((K8 & K9 & K22 & K18 & K23 & K2 & K10 & K16 & K15 & K5 & K11 & K12 & K13) & K19 & K29).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold DR2, sb_room in *.
  pose proof (ubt_pb1 _ _ (tfa_ub HH)) as HPB1.
  pose proof (dsl_l_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cml. pose proof (dsl_d_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cmd.
  pose proof (sb_nb_range X (ds_l_max_code X + 1 - 257)) as Hnb.
  destruct (Z.le_gt_cases (ds_bi_valid X) 11) as [A1|A1].
  - assert (Ebv : ds_bi_valid (send_bits X (ds_l_max_code X + 1 - 257) 5) = ds_bi_valid X + 5)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rund_open 80%nat [false; false; false; false; true; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 42); RVal (ELit 0); RVal (EVar 43); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0)]
      (DKP ++ [(19, EAdd (EVar 32) (ELit 2750)); (29, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb;
       ds_l_max_code X; ds_d_max_code X] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; run_post).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; run_post).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    1: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    d_fin HF0 HB HRC MS MP. st_eq; rewrite ?szwrap32_small by lia; seq_close.
  - specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (ds_l_max_code X + 1 - 257) 5) = ds_bi_valid X + 5 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    rund_open 140%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false]
      [RVal (ELit 0); RVal (EVar 42); RVal (ELit 0); RVal (EVar 43); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0);
       RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40)]
      (DKP ++ [(19, EAdd (EVar 32) (ELit 2750)); (29, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb;
       ds_l_max_code X; ds_d_max_code X] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
    34: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    33: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    32: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    31: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    30: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    29: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    28: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    27: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    26: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    25: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    24: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    23: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    22: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    21: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    20: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    19: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    18: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sok.
    19: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    18: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    4: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_fb.
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_vb; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_ob_pins; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    1: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_sc.
    54: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    53: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    52: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    51: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    50: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    49: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    48: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    47: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    46: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    45: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    44: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    43: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    42: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    41: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    40: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    39: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    38: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    37: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    36: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    35: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    34: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    33: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    32: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    31: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    30: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    29: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    28: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    27: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    26: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    25: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    24: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    23: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    22: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    21: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    20: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    19: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    18: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    17: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    16: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    15: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    14: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    13: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    12: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    11: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    10: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    9: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    1: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post; lazymatch goal with |- zaluw ALU_SRL _ _ = 0 => srl_ub | |- _ => idtac end).
    d_fin HF0 HB HRC MS MP. st_eq; rewrite ?szwrap32_small by lia; seq_close.
Qed.

End Walk.
End FXG.
