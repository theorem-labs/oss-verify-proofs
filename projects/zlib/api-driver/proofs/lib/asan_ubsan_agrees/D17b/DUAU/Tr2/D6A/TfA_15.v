(* by hand after the tool (rows 28 .. 30): the both code has the ASan code's shape here and the
   same registers for max_blindex / static_lenb / opt_lenb (a5 / a1 / a2): sz1A (f + 0x618 .. f + 0x698), lowA (f +
   0x154 .. f + 0x698) and SZPCA (f + 0x6a4 / f + 0x720 / f + 0x88c) differ in numbers and in sz1A's branch directions.
   sz2A's post differs in words: on the both image &bi_valid is in a0 (x10) and bi_valid in t2 (x7), both only on the
   not-stored exits (the ASan text: x22 on every exit, x13); its frame list is [7; 10; 13; 16]. The comment below and
   the kit are the ASan text's. *)
(*         (trees.c): _tr_flush_block on the dsl ASan image, part 15: the block sizes: opt_len += 3 (mb +
   1) + 14 stored, opt_lenb / static_lenb and the strategy (+0xb88 .. +0xc00, D6U/TFB6u_5's sz1_blk over X6of / OLB0),
   the level <= 0 entry (+0x440: both lenb = stored_len + 5), and the arm selection (+0xc00: stored at +0xc10, else
   bi_valid behind its shadow check, then static (+0xc4c) or dynamic (+0xd24)). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1w. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require CompressBlk6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_5.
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
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).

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


(* the sizes' registers: KR, max_blindex, static_lenb, opt_lenb *)
Definition ZR (R : bvmap 5 word) (mb slb olb0 : Z) : Prop :=
  KR R /\ getr R 15 = zw mb /\ getr R 11 = zw slb /\ getr R 12 = zw olb0.
Definition ZRP : list (Z * expr) := TfA_4.KPA ++ [(15, EVar 38); (11, EVar 39); (12, EVar 40)].

Definition zC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrAU.f__tr_flush_block + 0x698)); (addr! (AddrAU.f__tr_flush_block + 0x6a4));
   (addr! (AddrAU.f__tr_flush_block + 0x720)); (addr! (AddrAU.f__tr_flush_block + 0x88c))] [].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 -, 38 mb, 39 opt_len / static_lenb, 40 static_len / opt_lenb,
   41 strategy / bi_valid *)
Definition zVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 1);
   (38%nat, 19); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 32)].

Local Ltac runz fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in zVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs zC fuel dirs rdv pinsv vbv NoRegions pv NoVals (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).

Local Ltac rod_t HRC MS :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              apply MS; lia
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_t :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              apply sub_franges_here; unfold dsl_SIZE; cbn; lia ]);
  apply agree_out_refl.
Local Ltac gr_t := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.

Local Ltac szside EO ES mb X :=
  replace (mb * 2 ^ 1 + mb + ds_opt_len X + 27) with (ds_opt_len X + (mb * 2 ^ 1 + mb) + 27) by lia; rewrite <- ?EO, <- ?ES.

Local Ltac sz1_fin HF0 HB HRC MS :=
  lazymatch goal with
  | Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch M with
      | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 8 ?v1) =>
          rewrite (Z_to_le_bytes_eqm 8 v1 (wrap64 v1)) in Hms
            by (rewrite wrap64_mod; cbn [Z.of_nat Z.mul Pos.mul]; rewrite Z.mod_mod by lia; reflexivity);
          let H1 := fresh "HBR" in
          pose proof (BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb (tfa_FS HH) M0 _ (wrap64 v1) HB) as H1;
          exists R, (wbytes M0 (zw a1) (Z_to_le_bytes 8 (wrap64 v1))); split; [exact Hms|]; clear Hms;
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|]; clear H1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of; f_equal; f_equal; lia
                   | rod_t HRC MS | ag_t | gr_t ] | ]
      end
  end.

Local Ltac zreg HR Hfr EO ES mb X :=
  lazymatch goal with |- getr ?R ?r = _ =>
    tryif (rewrite (Hfr r) by reflexivity) then assumption
    else (let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal; try (szside EO ES mb X);
          first [reflexivity | lia | symmetry; exact ES | symmetry; exact EO])
  end.
Local Ltac zregs HR Hfr EO ES mb X :=
  split; [ unfold ZR; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; repeat split; zreg HR Hfr EO ES mb X
         | bt_fr_weak Hfr ].

Lemma sz1A : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 -> getr regs 15 = zw mb -> 0 <= mb <= 18 ->
  0 <= ds_opt_len X < 2 ^ 64 -> 0 <= ds_static_len X < 2 ^ 64 -> 0 <= ds_strategy X <= 4 ->
  let X6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of X mb in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f__tr_flush_block + 0x618)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrAU.f__tr_flush_block + 0x698)) : word) m' s6a_rom)
    /\ FIW m1 m m' X6 /\ ZR R mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB X6) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0 X6)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb.
  intros regs m1 m X mb HF HK Hbufp P15 Hmb Hol Hsl Hst. cbv zeta. pose proof HF as HF0.
  open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (dsl_opt_len _ _ _ _ _ _ _ _ Hsc) as Col. pose proof (dsl_static_len _ _ _ _ _ _ _ _ Hsc) as Csl.
  pose proof (dsl_strategy _ _ _ _ _ _ _ _ Hsc) as Cst.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB_eq X mb ltac:(lia) ltac:(lia)) as EO. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB_eq X mb) as ES.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of X mb)) as RO. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB_range (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of X mb)) as RS.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB0. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.strategy_X6of. unfold Z_FIXED.
  destruct (Z.leb_spec (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.SLB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of X mb)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.OLB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_5.X6of X mb))) as [C1|C1]; cbn [orb].
  - runz 40%nat [true; true; true] [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40)]
        (TfA_4.KPA ++ [(15, EVar 38)]) [S; last; len; bufp; SP; 0; mb; ds_opt_len X; ds_static_len X] X.
    all: run_post.
    all: try (szside EO ES mb X; exact C1).
    sz1_fin HF0 HB HRC MS. zregs HR Hfr EO ES mb X.
  - destruct (Z.eqb_spec (ds_strategy X) 4) as [C2|C2].
    + runz 50%nat [true; true; false; false; false]
          [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41)]
          (TfA_4.KPA ++ [(15, EVar 38)]) [S; last; len; bufp; SP; 0; mb; ds_opt_len X; ds_static_len X; ds_strategy X] X.
      all: run_post.
      all: try (szside EO ES mb X; lia).
      sz1_fin HF0 HB HRC MS. zregs HR Hfr EO ES mb X.
    + runz 50%nat [true; true; false; false; true]
          [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41)]
          (TfA_4.KPA ++ [(15, EVar 38)]) [S; last; len; bufp; SP; 0; mb; ds_opt_len X; ds_static_len X; ds_strategy X] X.
      all: run_post.
      all: try (szside EO ES mb X; lia).
      sz1_fin HF0 HB HRC MS. zregs HR Hfr EO ES mb X.
Qed.


Definition SZPCA (sto sta : bool) : word :=
  if sto then ((waddr! (AddrAU.f__tr_flush_block + 0x6a4)) : word)
  else if sta then ((waddr! (AddrAU.f__tr_flush_block + 0x720)) : word)
  else ((waddr! (AddrAU.f__tr_flush_block + 0x88c)) : word).

Local Ltac zpost HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|];
      split; [unfold ZR; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; bt_regs_of HR Hfr|]
  end.

Lemma sz2A : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> 0 <= bufp < 2 ^ 64 -> 0 <= mb <= 18 ->
  0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X <= 16 ->
  let sto := (len + 4 <=? olb0) && negb (bufp =? 0) in
  let sta := slb =? olb0 in
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x698)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (SZPCA sto sta) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ ZR R mb slb olb0
    /\ (sto = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 5940) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bi_valid X)
                       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 5940) / 2 ^ 3 + 2147450880))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [7; 10; 13; 16]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X mb slb olb0 HF (HK & P15 & P11 & P12) Hbufp Hmb Hslb Holb Hbv. cbv zeta.
  open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (dsl_bi_valid _ _ _ _ _ _ _ _ Hsc) as Cbv.
  unfold SZPCA.
  destruct (Z.eqb_spec bufp 0) as [Eb|Eb]; cbn [negb andb].
  - rewrite Bool.andb_false_r.
    destruct (Z.eqb_spec slb olb0) as [Es|Es].
    + runz 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 41)] ZRP
          [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
      all: run_post.
      zpost HR Hfr. split; [intros _; split; [bt_reg1 HR Hfr | split; bt_reg1 HR Hfr] | bt_fr_weak Hfr].
    + runz 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 41)] ZRP
          [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
      all: run_post.
      zpost HR Hfr. split; [intros _; split; [bt_reg1 HR Hfr | split; bt_reg1 HR Hfr] | bt_fr_weak Hfr].
  - rewrite Bool.andb_true_r.
    destruct (Z.leb_spec (len + 4) olb0) as [Cl|Cl].
    + runz 30%nat [false; false] NoReads ZRP [S; last; len; bufp; SP; 0; mb; slb; olb0] X.
      all: run_post.
      zpost HR Hfr. split; [intros X0; discriminate | bt_fr_weak Hfr].
    + destruct (Z.eqb_spec slb olb0) as [Es|Es].
      * runz 30%nat [false; true; false; false] [RVal (ELit 0); RVal (EVar 41)] ZRP
            [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
        all: run_post.
        zpost HR Hfr. split; [intros _; split; [bt_reg1 HR Hfr | split; bt_reg1 HR Hfr] | bt_fr_weak Hfr].
      * runz 30%nat [false; true; false; true] [RVal (ELit 0); RVal (EVar 41)] ZRP
            [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
        all: run_post.
        zpost HR Hfr. split; [intros _; split; [bt_reg1 HR Hfr | split; bt_reg1 HR Hfr] | bt_fr_weak Hfr].
Qed.

(* +0x440, level <= 0: both block sizes are stored_len + 5 *)
Lemma lowA : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f__tr_flush_block + 0x154)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrAU.f__tr_flush_block + 0x698)) : word) m s6a_rom)
    /\ ZR R 0 (len + 5) (len + 5)
    /\ (forall r : reg, reg_in r [11; 12; 15]%bv = false -> getr R r = getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp. open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  runz 20%nat NoDirs NoReads TfA_4.KPA [S; last; len; bufp; SP] X.
  all: run_post.
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|];
      split; [unfold ZR; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; bt_regs_of HR Hfr | bt_fr_weak Hfr]
  end.
Qed.

End Walk.
End FXG.
