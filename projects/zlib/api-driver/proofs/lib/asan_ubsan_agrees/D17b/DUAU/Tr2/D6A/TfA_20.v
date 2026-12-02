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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1w. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_17. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_19. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrAlign6a.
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


(* the send's equations: the new bi_buf (BitsModel2.nb_eqm2), its two bytes, the flushed carry, bi_valid *)
Local Ltac modeq :=
  lazymatch goal with
  | |- ?A mod 2 ^ 16 = ?B mod 2 ^ 16 =>
      first [ reflexivity | f_equal; lia | rewrite <- (Z.mod_add B 1 (2 ^ 16)) by lia; f_equal; lia ]
  end.
Local Ltac nbt := unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | modeq].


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


Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation DK := (TfA_19.DK S sp last).
Local Abbreviation DR2 := (TfA_19.DR2 S sp last).


(* ---------------- the both image: the arm's two stores into its own frame (row 40, way (A)) ---------------- *)

(* two memories that take the same store are related pointwise as they were *)
Lemma wbytes_rel : forall (P : option byte -> option byte -> Prop), (forall b : byte, P (Some b) (Some b)) ->
  forall (bs : list byte) (m m1 : word -> option byte) (a x : word),
    P (m1 x) (m x) -> P (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m1 a bs x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs x).
Proof using .
  intros P HP bs. induction bs as [|b rest IH]; intros m m1 a x H; [exact H|].
  cbn [wbytes]. apply IH. cbv beta. destruct (bv_eqb x a); [apply HP | exact H].
Qed.

(* FI across one store into the frame's spill slots, taken by the base memory too *)
Lemma fi_rebase : forall (m1 m : word -> option byte) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (a : Z) (bs : list byte),
  FI m1 m X -> SP <= a -> a + Z.of_nat (length bs) <= SP + 24 ->
  FI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) X.
Proof using HLb Hcf.
  intros m1 m X a bs HF Ha Hb. pose proof HF as (HB & HRC & HAG & MF & HG & HP & HG1 & HK).
  pose proof (TfA_1.tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (SH1 & SH2).
  unfold HIGHMEM_LO, TFB_FRAME6a, BT_FRAME6a in SH1.
  pose proof Hcf as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof MF as MF'. unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF'.
  assert (Hl : 0 <= Z.of_nat (length bs)) by lia.
  split.
  { pose proof (BR_st_other _ _ _ _ F mem0 S p PBL HLb m X a bs HB) as H2.
    exact (H2 ltac:(lia) ltac:(lia) ltac:(unfold dsl_SIZE; lia) ltac:(lia)
              ltac:(eapply sub_franges_mono; [exact HsubF | lia | lia])). }
  split.
  { apply (trees_rod_clearA_wr _ _ HRC). apply wr_ok_wbytes; [apply wr_ok_refl | | lia | lia].
    intros x Hx. apply MF'. lia. }
  split.
  { intros x Hx. exact (wbytes_rel (fun u v => v = u) (fun b => eq_refl) bs m m1 (zw a) x (HAG x Hx)). }
  split; [exact (mapped_wbytes _ _ _ _ _ MF)|].
  split.
  { intros x. exact (wbytes_rel (fun u v => u <> None -> v <> None) (fun b H => H) bs m m1 (zw a) x (HG x)). }
  split; [apply agree_out_wbytes; [exact HP | lia | lia | apply sub_franges_here; lia]|].
  split; [eapply mem_grows_trans; [exact HG1 | apply wbytes_grows]|].
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtKeepA.fk_out_trans _ LB mem m _ HK).
  apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtKeepA.fk_out_weaken [(SP, 128)] _ LB m _).
  - apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.BtKeepA.fk_out_of_agree.
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros y [Hy|[]]. unfold TfA_1.GK. cbn [in_franges]. left. exact Hy.
Qed.

Definition FIS (a : Z) (m1 m1' m m' : word -> option byte) (X' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  FI m1' m' X' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(a, 8)] m1 m1' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows m1 m1'
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TfA_1w.G2 S p PBL ++ [(a, 8)]) m m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk.mem_grows m m'.

(* after the third send: DK, d_max_code = dcodes - 1 (s3), lcodes = l_max_code + 1 (a7), the new bi_valid (t4) *)
Definition DR3 (R : bvmap 5 word) (mb lm dm : Z) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  DK R mb /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lm + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X).

Definition LR (R : bvmap 5 word) (mb lm dm r : Z) (X : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2047)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5940) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5940) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lm + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (mb + 1 - r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_bl_order + r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_bl_order + r)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2748) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5936) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 14 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 16
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5936) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 40) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 31
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor (S + 2748) (-1)).

Definition dC3 : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrAU.f__tr_flush_block + 0xdec)); (addr! (AddrAU.f__tr_flush_block + 0xfb0))] [].

Local Ltac rund3 fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in TfA_19.dVB2 in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dC3 fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
(* the run opened: its six asserts left as goals 1-6, closed one sentence each *)
Local Ltac rund3_open fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in TfA_19.dVB2 in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_open s6a_segs dC3 fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac srl_ub :=
  lazymatch goal with
  | |- zaluw ALU_SRL ?v (Z.lxor ?b (-1)) = 0 =>
      let Hv := fresh "Hv" in
      assert (Hv : 0 <= v < 2 ^ 15) by first [ lia | rewrite Z.mod_small by lia; lia ];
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

(* the five side goals of a store that lies in F outside the state and the pending buffer (a spill slot) *)
Local Ltac oth HFf :=
  rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul];
  first [ lia | unfold dsl_SIZE in *; lia | eapply sub_franges_mono; [exact HFf | lia | lia] ].

(* BR across the walk's stores, the spill slots among them *)
Local Ltac br_fwdS HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdS HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | SP + 16 =>
              match goal with HFf : sub_franges F _ _ |- _ =>
                pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1) as H2;
                specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf))
              end
          | SP + 8 =>
              match goal with HFf : sub_franges F _ _ |- _ =>
                pose proof (BR_st_other sg AL AD AB F mem0 S p PBL HL M1 s1 a (Z_to_le_bytes w v) H1) as H2;
                specialize (H2 ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf) ltac:(oth HFf))
              end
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

(* every store lies in the state, the pending buffer or the frame *)
Local Ltac rod_t3 HRC MS MP MF :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia | apply MF; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
(* where the memory changed: the state, the pending buffer, the spill's slot *)
Local Ltac ag_all :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia
                    | apply sub_franges_later; apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.
Local Ltac gr_s Hx := first [exact Hx | apply wbytes_grows; gr_s Hx].

(* the innermost store of a memory term: (the memory under it, its address, its bytes) *)
Local Ltac spill_of M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch M1 with
      | wbytes _ _ _ => spill_of M1
      | _ => constr:((M1, a, bs))
      end
  end.

(* the end of a run whose FIRST store is the spill: re-base on that store, then FI over the stores above it (the
   state's equation left as the one goal); the cell of the spilled flag, the registers, the frame *)
Local Ltac d3_fin m1 HF0 HB HRC MS MP MF :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdS HB M;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          let t := spill_of M in
          lazymatch t with
          | (?m0, ?a, ?bs) =>
              let HFr := fresh "HFr" in
              pose proof (fi_rebase _ _ _ a bs HF0 ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as HFr;
              exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|];
              split; [| split; [apply (cell_write_same s6a_segs); [lia | cbn; lia]
                               | split; [try unfold TfA_19.DK; bt_regs_of HR Hfr | bt_fr_weak Hfr]]];
              unfold FIS;
              split; [| split; [apply agree_out_wbytes;
                                 [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia]
                               | split; [apply wbytes_grows | split; [ag_all | gr_t]]]];
              apply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ (wbytes m0 (zw a) bs) M _);
              apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HFr);
              [ eapply BR_eqst; [exact H1|] | rod_t3 HRC MS MP MF | ag_t2
              | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; gr_s Hx ]
          end
      end
  end.
(* d3_fin as two sentences: its store walk alone, then the rest word for word *)
Local Ltac d3_fin_a HB :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdS HB M
  end.
Local Ltac d3_fin_b m1 HF0 HRC MS MP MF :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          let t := spill_of M in
          lazymatch t with
          | (?m0, ?a, ?bs) =>
              let HFr := fresh "HFr" in
              pose proof (fi_rebase _ _ _ a bs HF0 ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as HFr;
              exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|];
              split; [| split; [apply (cell_write_same s6a_segs); [lia | cbn; lia]
                               | split; [try unfold TfA_19.DK; bt_regs_of HR Hfr | bt_fr_weak Hfr]]];
              unfold FIS;
              split; [| split; [apply agree_out_wbytes;
                                 [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia]
                               | split; [apply wbytes_grows | split; [ag_all | gr_t]]]];
              apply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ (wbytes m0 (zw a) bs) M _);
              apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HFr);
              [ eapply BR_eqst; [exact H1|] | rod_t3 HRC MS MP MF | ag_t2
              | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; gr_s Hx ]
          end
      end
  end.

Lemma d3A : forall regs m1 m X mb lm dm,
  FI m1 m X -> DR2 regs mb lm dm X -> 0 <= mb <= 18 -> 0 <= bufp < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL X 5 ->
  0 <= lm < 573 -> 0 <= dm < 60 ->
  exists R m1' m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xc5c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xdec)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FIS (SP + 16) m1 m1' m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (dm + 1 - 1) 5) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m1' (SP + 16) 8 0
    /\ DR3 R mb lm dm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (dm + 1 - 1) 5)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [6; 7; 14; 19; 21; 24; 28; 29; 30; 31]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb Hcf.
  intros regs m1 m X mb lm dm HF H2 Hmb Hbufp HBI Hroom Hl Hd. pose proof HF as HF0. open_fi HF.
  destruct H2 as ((K8 & K9 & K22 & K18 & K23 & K2 & K10 & K16 & K15 & K5 & K11 & K12 & K13) & K6 & K17 & K29).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold DR3, sb_room in *.
  pose proof (ubt_pb1 _ _ (tfa_ub HH)) as HPB1.
  pose proof (tfa_rF HH) as HRF. unfold TFB_FRAME6a, BT_FRAME6a in HRF.
  pose proof Hcf as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof (sb_nb_range X (dm + 1 - 1)) as Hnb.
  assert (Efl : Z.lxor (if dm <? dm + 1 then 1 else 0) 1 = 0)
    by (replace (dm <? dm + 1) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
  destruct (Z.le_gt_cases (ds_bi_valid X) 11) as [A1|A1].
  - assert (Ebv : ds_bi_valid (send_bits X (dm + 1 - 1) 5) = ds_bi_valid X + 5)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rund3_open 60%nat [true; false; false; false; false] [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0)]
      (TfA_19.DKP ++ [(6, EAdd (EVar 43) (ELit 1)); (17, EAdd (EVar 42) (ELit 1)); (29, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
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
    rewrite Efl in Hms.
    d3_fin_a HB.
    lazymatch goal with
    | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let t := spill_of M in lazymatch t with (?m0, ?a, ?bs) =>
          let HFr := fresh "HFr" in
          pose proof (fi_rebase _ _ _ a bs HF0 ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as HFr;
          exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|] end
    end.
    1: split; [| split; [apply (cell_write_same s6a_segs); [lia | cbn; lia] | ]].
    2: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => split; [try unfold TfA_19.DK; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
    1: unfold FIS.
    1: split.
    2: split; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
               | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia] |].
    2: split; [apply wbytes_grows |].
    2: split; [ag_all | gr_t].
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => let t := spill_of M in lazymatch t with (?m0, ?a, ?bs) =>
         apply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ (wbytes m0 (zw a) bs) M _) end end.
    1: apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HFr).
    4: (let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; gr_s Hx).
    3: ag_t2.
    2: apply (trees_rod_clearA_wr _ _ HRC); do 6 (try (apply wr_ok_wbytes; [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx; first [apply MS; lia | apply MP; lia | apply MF; lia] | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    2: repeat (apply wr_ok_wbytes; [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx; first [apply MS; lia | apply MP; lia | apply MF; lia] | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]); apply wr_ok_refl.
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => lazymatch goal with H1 : BR _ _ _ _ _ _ _ _ _ M _ |- _ => eapply BR_eqst; [exact H1|] end end.
    st_eq. all: rewrite ?szwrap32_small by lia. 4: seq_close. 3: seq_close. 2: seq_close. 1: seq_close.
  - specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (dm + 1 - 1) 5) = ds_bi_valid X + 5 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    rund3_open 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                   false; false; false; false; false; false; false; false; true; false]
      [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 40)]
      (TfA_19.DKP ++ [(6, EAdd (EVar 43) (ELit 1)); (17, EAdd (EVar 42) (ELit 1)); (29, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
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
    rewrite Efl in Hms.
    d3_fin_a HB.
    lazymatch goal with
    | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        let t := spill_of M in lazymatch t with (?m0, ?a, ?bs) =>
          let HFr := fresh "HFr" in
          pose proof (fi_rebase _ _ _ a bs HF0 ltac:(lia) ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as HFr;
          exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|] end
    end.
    1: split; [| split; [apply (cell_write_same s6a_segs); [lia | cbn; lia] | ]].
    2: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => split; [try unfold TfA_19.DK; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
    1: unfold FIS.
    1: split.
    2: split; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
               | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia] |].
    2: split; [apply wbytes_grows |].
    2: split; [ag_all | gr_t].
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => let t := spill_of M in lazymatch t with (?m0, ?a, ?bs) =>
         apply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ (wbytes m0 (zw a) bs) M _) end end.
    1: apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HFr).
    4: (let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; gr_s Hx).
    3: ag_t2.
    2: apply (trees_rod_clearA_wr _ _ HRC); do 6 (try (apply wr_ok_wbytes; [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx; first [apply MS; lia | apply MP; lia | apply MF; lia] | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ])).
    2: repeat (apply wr_ok_wbytes; [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx; first [apply MS; lia | apply MP; lia | apply MF; lia] | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]); apply wr_ok_refl.
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => lazymatch goal with H1 : BR _ _ _ _ _ _ _ _ _ M _ |- _ => eapply BR_eqst; [exact H1|] end end.
    st_eq. all: rewrite ?szwrap32_small by lia. 4: seq_close. 3: seq_close. 2: seq_close. 1: seq_close.
Qed.

(* the end of a run whose LAST store is the spill: FI over the stores under it (the state's equation left as the one
   goal), then the re-basing on that store; the registers, the frame *)
Local Ltac d4_fin m1 HF0 HB HRC MS MP :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch M with
      | wbytes ?M0 (zw ?a) ?bs =>
          br_fwdS HB M0;
          lazymatch goal with
          | H1 : BR _ _ _ _ _ _ _ _ _ M0 ?s1 |- _ =>
              exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|];
              split; [| split; [bt_regs_of HR Hfr | bt_fr_weak Hfr]];
              unfold FIS;
              split; [| split; [apply agree_out_wbytes;
                                 [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia]
                               | split; [apply wbytes_grows | split; [ag_all | gr_t]]]];
              apply fi_rebase; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia];
              eapply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ _ M0 _);
              apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
              [ eapply BR_eqst; [exact H1|] | rod_t2 HRC MS MP | ag_t2 | gr_t ]
          end
      end
  end.
(* d4_fin as two sentences: its store walk alone, then the rest word for word *)
Local Ltac d4_fin_a HB :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch M with
      | wbytes ?M0 (zw ?a) ?bs =>
          br_fwdS HB M0
  end end.
Local Ltac d4_fin_b m1 HF0 HRC MS MP :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch M with
      | wbytes ?M0 (zw ?a) ?bs =>
          lazymatch goal with
          | H1 : BR _ _ _ _ _ _ _ _ _ M0 ?s1 |- _ =>
              exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|];
              split; [| split; [bt_regs_of HR Hfr | bt_fr_weak Hfr]];
              unfold FIS;
              split; [| split; [apply agree_out_wbytes;
                                 [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia]
                               | split; [apply wbytes_grows | split; [ag_all | gr_t]]]];
              apply fi_rebase; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia];
              eapply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ _ M0 _);
              apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
              [ eapply BR_eqst; [exact H1|] | rod_t2 HRC MS MP | ag_t2 | gr_t ]
          end
      end
  end.

Lemma d4A : forall regs m1 m X mb lm dm,
  FI m1 m X -> DR3 regs mb lm dm X -> 3 <= mb <= 18 -> 0 <= bufp < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.sb_room PBL X 4 ->
  0 <= lm < 573 -> 0 <= dm < 60 ->
  exists R m1' m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xdec)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0xfb0)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FIS (SP + 8) m1 m1' m m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (mb + 1 - 4) 4) /\ LR R mb lm dm 0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.send_bits X (mb + 1 - 4) 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 7; 14; 18; 21; 24; 25; 26; 28; 29; 30; 31]%bv = false ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb Hcf.
  intros regs m1 m X mb lm dm HF H3 Hmb Hbufp HBI Hroom Hl Hd. pose proof HF as HF0. open_fi HF.
  destruct H3 as ((K8 & K9 & K22 & K18 & K23 & K2 & K10 & K16 & K15 & K5 & K11 & K12 & K13) & K19 & K17 & K29).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold LR, sb_room in *.
  pose proof (ubt_pb1 _ _ (tfa_ub HH)) as HPB1.
  pose proof (tfa_rF HH) as HRF. unfold TFB_FRAME6a, BT_FRAME6a in HRF.
  pose proof Hcf as (Hk & HsubF & Hmapf & HdS & HdP).
  unfold mapped, TFB_FRAME6a, BT_FRAME6a, dsl_SIZE in Hk, HsubF, Hmapf, HdS, HdP.
  pose proof (sb_nb_range X (mb + 1 - 4)) as Hnb.
  destruct (Z.le_gt_cases (ds_bi_valid X) 12) as [A1|A1].
  - assert (Ebv : ds_bi_valid (send_bits X (mb + 1 - 4) 4) = ds_bi_valid X + 4)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rund3_open 80%nat [true; false; false; false] [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0)]
      (TfA_19.DKP ++ [(19, EVar 43); (17, EAdd (EVar 42) (ELit 1)); (29, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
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
    8: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    7: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    6: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    5: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    4: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    3: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    2: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    1: (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_go; run_post).
    d4_fin_a HB.
    lazymatch goal with
    | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        lazymatch M with wbytes ?M0 (zw ?a) ?bs => exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|] end
    end.
    1: split; [| lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => split; [bt_regs_of HR Hfr | bt_fr_weak Hfr] end].
    1: unfold FIS.
    1: split.
    2: split; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
               | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia] |].
    2: split; [apply wbytes_grows |].
    2: split; [ag_all | gr_t].
    1: apply fi_rebase; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia].
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => lazymatch M with wbytes ?M0 _ _ =>
         eapply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ _ M0 _) end end.
    1: apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0).
    4: gr_t.
    3: ag_t2.
    2: (rod_t2 HRC MS MP).
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => lazymatch M with wbytes ?M0 _ _ =>
         lazymatch goal with H1 : BR _ _ _ _ _ _ _ _ _ M0 _ |- _ => eapply BR_eqst; [exact H1|] end end end.
    st_eq. all: rewrite ?szwrap32_small by lia. 4: seq_close. 3: seq_close. 2: seq_close. 1: seq_close.
  - specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (mb + 1 - 4) 4) = ds_bi_valid X + 4 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    rund3_open 140%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false;
                   false; false; false; false; false; false; false; true; false]
      [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 40)]
      (TfA_19.DKP ++ [(19, EVar 43); (17, EAdd (EVar 42) (ELit 1)); (29, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb; lm; dm] X.
    6: OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A.SymSplitF6a.symF_cut_acc.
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
    d4_fin_a HB.
    lazymatch goal with
    | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
        lazymatch M with wbytes ?M0 (zw ?a) ?bs => exists R, (wbytes m1 (zw a) bs), M; split; [exact Hms|] end
    end.
    1: split; [| lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => split; [bt_regs_of HR Hfr | bt_fr_weak Hfr] end].
    1: unfold FIS.
    1: split.
    2: split; [apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
               | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn; lia] |].
    2: split; [apply wbytes_grows |].
    2: split; [ag_all | gr_t].
    1: apply fi_rebase; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia].
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => lazymatch M with wbytes ?M0 _ _ =>
         eapply (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB _ _ M0 _) end end.
    1: apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0).
    4: gr_t.
    3: ag_t2.
    2: (rod_t2 HRC MS MP).
    1: lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => lazymatch M with wbytes ?M0 _ _ =>
         lazymatch goal with H1 : BR _ _ _ _ _ _ _ _ _ M0 _ |- _ => eapply BR_eqst; [exact H1|] end end end.
    st_eq. all: rewrite ?szwrap32_small by lia. 4: seq_close. 3: seq_close. 2: seq_close. 1: seq_close.
Qed.

End Walk.
End FXG.
