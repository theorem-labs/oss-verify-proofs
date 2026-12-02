(* by hand after the tool (rows 25 .. 27): on the both image the sixteen        are unrolled as
   on the ASan image (f + 0x268 .. f + 0x618, (addr removed) .. (addr removed)), each of 18 .. 4 behind UBSan's pointer test on a1 =
   &bl_tree (S + 2748), set once at the first        the predicate KRB (KR and a1) is given by blpA_18, taken and given
   back by blpA_17 .. blpA_5, taken by blpA_4 (whose shadow byte goes through a1); the pins BLP; blp_postB; the chain's
   early exits take KRB's KR half. Every frame list holds 12 (the shadow byte goes through a2). The comment below and
   the kit are the ASan text's. *)
(*         (trees.c): _tr_flush_block on the dsl ASan image, part 14: build_bl_tree's max_blindex, the
          of bl_tree[bl_order[i]].Len for i = 18 .. 3 (+0x84c .. +0xb88), each behind its shadow check, and their chain
   to x15 = D6U/TFB6u_4's mbv (= build_bl_tree_loop 17 X 18, its mbv_eq). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRodA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TfA_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require CompressBlk6u_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require TFB6u_4.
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


Local Ltac blp_post HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      split; [ intros; bt_reg1 HR Hfr | bt_fr_weak Hfr ]
  end.

(* the both image: each       behind the first stands behind UBSan's pointer test on a1 = &bl_tree (S + 2748),
   set once at the first       (`add a1,s7,701`, (addr removed)): KR and that register; its pin for the runs *)
Definition KRB (R : bvmap 5 word) : Prop := KR R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 2748).
Definition BLP : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TfA_4.KPA ++ [(11, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2748))].

(* blp_post for a lemma whose post is KRB *)
Local Ltac blp_postB HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|];
      split; [ split; [ unfold TfA_3.KR; bt_regs_of HR Hfr
                      | first [ bt_reg1 HR Hfr
                              | let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; f_equal; lia ] ] |];
      split; [ intros; bt_reg1 HR Hfr | bt_fr_weak Hfr ]
  end.

Definition bC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.FBv [] [EVar 1%nat] [(addr! (AddrAU.f__tr_flush_block + 0x29c)); (addr! (AddrAU.f__tr_flush_block + 0x2d0)); (addr! (AddrAU.f__tr_flush_block + 0x300)); (addr! (AddrAU.f__tr_flush_block + 0x330)); (addr! (AddrAU.f__tr_flush_block + 0x3b8)); (addr! (AddrAU.f__tr_flush_block + 0x3e8)); (addr! (AddrAU.f__tr_flush_block + 0x418)); (addr! (AddrAU.f__tr_flush_block + 0x448)); (addr! (AddrAU.f__tr_flush_block + 0x478)); (addr! (AddrAU.f__tr_flush_block + 0x4a8)); (addr! (AddrAU.f__tr_flush_block + 0x4d8)); (addr! (AddrAU.f__tr_flush_block + 0x508)); (addr! (AddrAU.f__tr_flush_block + 0x538)); (addr! (AddrAU.f__tr_flush_block + 0x578)); (addr! (AddrAU.f__tr_flush_block + 0x5f8)); (addr! (AddrAU.f__tr_flush_block + 0x618))] [].


Lemma blpA_18 : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 15 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x268)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 15 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x29c)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 15 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 18)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 15) 0) as [E|E].
  2: run bC 16%nat [true; false; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 15))] TfA_4.KPA [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [true; false; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 15))] TfA_4.KPA [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_17 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 1 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x29c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 1 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x2d0)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 1 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 17)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 1) 0) as [E|E].
  2: run bC 16%nat [true; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 1))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [true; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 1))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_16 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 14 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x2d0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 14 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x300)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 14 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 16)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 14) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 14))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 14))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_15 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 2 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x300)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 2 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x330)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 2 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 15)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 2) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 2))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 2))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_14 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 13 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x330)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 13 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x3b8)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 13 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 14)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 13) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 13))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 13))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_13 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 3 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x3b8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 3 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x3e8)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 3 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 13)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 3) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 3))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 3))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_12 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 12 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x3e8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 12 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x418)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 12 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 12)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 12) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 12))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 12))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_11 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 4 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x418)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 4 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x448)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 4 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 11)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 4) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 4))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 4))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_10 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 11 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x448)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 11 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x478)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 11 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 10)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 11) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 11))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 11))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_9 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 5 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x478)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 5 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x4a8)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 5 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 9)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 5) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 5))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 5))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_8 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 10 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x4a8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 10 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x4d8)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 10 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 8)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 10) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 10))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 10))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_7 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 6 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x4d8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 6 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x508)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 6 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 7)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 6) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 6))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 6))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_6 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 9 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x508)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 9 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x538)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 9 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 6)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 9) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 9))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 9))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_5 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 7 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x538)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 7 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x578)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KRB R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 7 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 5)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 7) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 7))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 7))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_postB HR Hfr.
Qed.

Lemma blpA_4 : forall regs m1 m X,
  FI m1 m X -> KRB regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 8 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x578)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 8 =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x5f8)) : word)
                    else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KR R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 8 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 4)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (HK0 & K11). pose proof HK0 as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 8) 0) as [E|E].
  2: run bC 16%nat [false; true; false] [RVal (ELit 0); RVal (EApp1 4 (ELit 8))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  1: run bC 16%nat [false; true; true] [RVal (ELit 0); RVal (EApp1 4 (ELit 8))] BLP [S; last; len; bufp; SP] X.
     all: run_post.
  all: blp_post HR Hfr.
Qed.


(* the last      , +0xb64: bl_tree[bl_order[3] = 0].Len; x15 = 3 or 2, on to +0xb88 *)
Lemma blpA_last : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 0 < 65536 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x5f8)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KR R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (if negb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) 0 =? 0) then 3 else 2)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  run bC 16%nat [true] [RVal (ELit 0); RVal (EApp1 4 (ELit 0))] TfA_4.KPA [S; last; len; bufp; SP] X.
  all: run_post.
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; split; [| bt_fr_weak Hfr]
  end.
  let A := fresh "A" in symex_reg HR (15%bv : reg) as A; rewrite A; f_equal; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_1.tfF]; rewrite Ev.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 0) 0) as [E|E].
  - rewrite E. vm_compute. reflexivity.
  - replace (arr_get (ds_bl_tree_dl X) 0 <? 1) with false by (symmetry; apply Z.ltb_ge; lia). cbn [negb]. vm_compute. reflexivity.
Qed.

Lemma blprobesA : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 ->
  (forall k, 0 <= k < 39 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_bl_tree_dl X) k < 65536) ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x268)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block + 0x618)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ KR R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.mbv X)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12; 15]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HLb.
  intros regs m1 m X HF HK Hbufp Hty. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.TFB6u_4.mbv.
  assert (EXIT : forall R0 v, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f__tr_flush_block + 0x268)) : word) m s6a_rom)
                                  (mkst R0 ((waddr! (AddrAU.f__tr_flush_block + 0x618)) : word) m s6a_rom) ->
    KR R0 -> getr R0 15 = zw v -> (forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R0 r = getr regs r) ->
    exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrAU.f__tr_flush_block + 0x268)) : word) m s6a_rom)
                       (mkst R ((waddr! (AddrAU.f__tr_flush_block + 0x618)) : word) m s6a_rom)
      /\ KR R /\ getr R 15 = zw v /\ (forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R r = getr regs r)).
  { intros R0 v H0 K0 V0 F0. exists R0. split; [exact H0|]. split; [exact K0|]. split; [exact V0 | exact F0]. }
  destruct (blpA_18 regs m1 m X HF HK Hbufp (Hty 15 ltac:(lia))) as (R0 & H0 & K0 & V0 & F0).
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 15) 0) as [E0|E0]; cbn [negb];
    [| exact (EXIT R0 _ H0 (proj1 K0) (V0 E0) F0)].
  destruct (blpA_17 R0 m1 m X HF K0 Hbufp (Hty 1 ltac:(lia))) as (R1 & H1x & K1 & V1 & F1x).
  pose proof (mstepsF_trans _ _ _ _ _ H0 H1x) as H1. clear H0 H1x.
  assert (F1 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R1 r = getr regs r)
    by (intros r Hr; rewrite (F1x r Hr); exact (F0 r Hr)). clear F0 F1x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 1) 0) as [E1|E1]; cbn [negb];
    [| exact (EXIT R1 _ H1 (proj1 K1) (V1 E1) F1)].
  destruct (blpA_16 R1 m1 m X HF K1 Hbufp (Hty 14 ltac:(lia))) as (R2 & H2x & K2 & V2 & F2x).
  pose proof (mstepsF_trans _ _ _ _ _ H1 H2x) as H2. clear H1 H2x.
  assert (F2 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R2 r = getr regs r)
    by (intros r Hr; rewrite (F2x r Hr); exact (F1 r Hr)). clear F1 F2x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 14) 0) as [E2|E2]; cbn [negb];
    [| exact (EXIT R2 _ H2 (proj1 K2) (V2 E2) F2)].
  destruct (blpA_15 R2 m1 m X HF K2 Hbufp (Hty 2 ltac:(lia))) as (R3 & H3x & K3 & V3 & F3x).
  pose proof (mstepsF_trans _ _ _ _ _ H2 H3x) as H3. clear H2 H3x.
  assert (F3 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R3 r = getr regs r)
    by (intros r Hr; rewrite (F3x r Hr); exact (F2 r Hr)). clear F2 F3x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 2) 0) as [E3|E3]; cbn [negb];
    [| exact (EXIT R3 _ H3 (proj1 K3) (V3 E3) F3)].
  destruct (blpA_14 R3 m1 m X HF K3 Hbufp (Hty 13 ltac:(lia))) as (R4 & H4x & K4 & V4 & F4x).
  pose proof (mstepsF_trans _ _ _ _ _ H3 H4x) as H4. clear H3 H4x.
  assert (F4 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R4 r = getr regs r)
    by (intros r Hr; rewrite (F4x r Hr); exact (F3 r Hr)). clear F3 F4x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 13) 0) as [E4|E4]; cbn [negb];
    [| exact (EXIT R4 _ H4 (proj1 K4) (V4 E4) F4)].
  destruct (blpA_13 R4 m1 m X HF K4 Hbufp (Hty 3 ltac:(lia))) as (R5 & H5x & K5 & V5 & F5x).
  pose proof (mstepsF_trans _ _ _ _ _ H4 H5x) as H5. clear H4 H5x.
  assert (F5 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R5 r = getr regs r)
    by (intros r Hr; rewrite (F5x r Hr); exact (F4 r Hr)). clear F4 F5x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 3) 0) as [E5|E5]; cbn [negb];
    [| exact (EXIT R5 _ H5 (proj1 K5) (V5 E5) F5)].
  destruct (blpA_12 R5 m1 m X HF K5 Hbufp (Hty 12 ltac:(lia))) as (R6 & H6x & K6 & V6 & F6x).
  pose proof (mstepsF_trans _ _ _ _ _ H5 H6x) as H6. clear H5 H6x.
  assert (F6 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R6 r = getr regs r)
    by (intros r Hr; rewrite (F6x r Hr); exact (F5 r Hr)). clear F5 F6x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 12) 0) as [E6|E6]; cbn [negb];
    [| exact (EXIT R6 _ H6 (proj1 K6) (V6 E6) F6)].
  destruct (blpA_11 R6 m1 m X HF K6 Hbufp (Hty 4 ltac:(lia))) as (R7 & H7x & K7 & V7 & F7x).
  pose proof (mstepsF_trans _ _ _ _ _ H6 H7x) as H7. clear H6 H7x.
  assert (F7 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R7 r = getr regs r)
    by (intros r Hr; rewrite (F7x r Hr); exact (F6 r Hr)). clear F6 F7x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 4) 0) as [E7|E7]; cbn [negb];
    [| exact (EXIT R7 _ H7 (proj1 K7) (V7 E7) F7)].
  destruct (blpA_10 R7 m1 m X HF K7 Hbufp (Hty 11 ltac:(lia))) as (R8 & H8x & K8 & V8 & F8x).
  pose proof (mstepsF_trans _ _ _ _ _ H7 H8x) as H8. clear H7 H8x.
  assert (F8 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R8 r = getr regs r)
    by (intros r Hr; rewrite (F8x r Hr); exact (F7 r Hr)). clear F7 F8x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 11) 0) as [E8|E8]; cbn [negb];
    [| exact (EXIT R8 _ H8 (proj1 K8) (V8 E8) F8)].
  destruct (blpA_9 R8 m1 m X HF K8 Hbufp (Hty 5 ltac:(lia))) as (R9 & H9x & K9 & V9 & F9x).
  pose proof (mstepsF_trans _ _ _ _ _ H8 H9x) as H9. clear H8 H9x.
  assert (F9 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R9 r = getr regs r)
    by (intros r Hr; rewrite (F9x r Hr); exact (F8 r Hr)). clear F8 F9x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 5) 0) as [E9|E9]; cbn [negb];
    [| exact (EXIT R9 _ H9 (proj1 K9) (V9 E9) F9)].
  destruct (blpA_8 R9 m1 m X HF K9 Hbufp (Hty 10 ltac:(lia))) as (R10 & H10x & K10 & V10 & F10x).
  pose proof (mstepsF_trans _ _ _ _ _ H9 H10x) as H10. clear H9 H10x.
  assert (F10 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R10 r = getr regs r)
    by (intros r Hr; rewrite (F10x r Hr); exact (F9 r Hr)). clear F9 F10x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 10) 0) as [E10|E10]; cbn [negb];
    [| exact (EXIT R10 _ H10 (proj1 K10) (V10 E10) F10)].
  destruct (blpA_7 R10 m1 m X HF K10 Hbufp (Hty 6 ltac:(lia))) as (R11 & H11x & K11 & V11 & F11x).
  pose proof (mstepsF_trans _ _ _ _ _ H10 H11x) as H11. clear H10 H11x.
  assert (F11 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R11 r = getr regs r)
    by (intros r Hr; rewrite (F11x r Hr); exact (F10 r Hr)). clear F10 F11x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 6) 0) as [E11|E11]; cbn [negb];
    [| exact (EXIT R11 _ H11 (proj1 K11) (V11 E11) F11)].
  destruct (blpA_6 R11 m1 m X HF K11 Hbufp (Hty 9 ltac:(lia))) as (R12 & H12x & K12 & V12 & F12x).
  pose proof (mstepsF_trans _ _ _ _ _ H11 H12x) as H12. clear H11 H12x.
  assert (F12 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R12 r = getr regs r)
    by (intros r Hr; rewrite (F12x r Hr); exact (F11 r Hr)). clear F11 F12x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 9) 0) as [E12|E12]; cbn [negb];
    [| exact (EXIT R12 _ H12 (proj1 K12) (V12 E12) F12)].
  destruct (blpA_5 R12 m1 m X HF K12 Hbufp (Hty 7 ltac:(lia))) as (R13 & H13x & K13 & V13 & F13x).
  pose proof (mstepsF_trans _ _ _ _ _ H12 H13x) as H13. clear H12 H13x.
  assert (F13 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R13 r = getr regs r)
    by (intros r Hr; rewrite (F13x r Hr); exact (F12 r Hr)). clear F12 F13x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 7) 0) as [E13|E13]; cbn [negb];
    [| exact (EXIT R13 _ H13 (proj1 K13) (V13 E13) F13)].
  destruct (blpA_4 R13 m1 m X HF K13 Hbufp (Hty 8 ltac:(lia))) as (R14 & H14x & K14 & V14 & F14x).
  pose proof (mstepsF_trans _ _ _ _ _ H13 H14x) as H14. clear H13 H14x.
  assert (F14 : forall r : reg, reg_in r [10; 11; 12; 15]%bv = false -> getr R14 r = getr regs r)
    by (intros r Hr; rewrite (F14x r Hr); exact (F13 r Hr)). clear F13 F14x.
  destruct (Z.eqb_spec (arr_get (ds_bl_tree_dl X) 8) 0) as [E14|E14]; cbn [negb];
    [| exact (EXIT R14 _ H14 K14 (V14 E14) F14)].
  destruct (blpA_last R14 m1 m X HF K14 Hbufp (Hty 0 ltac:(lia))) as (RL & HLx & KL & VL & FLx).
  pose proof (mstepsF_trans _ _ _ _ _ H14 HLx) as HL.
  apply (EXIT RL _ HL KL VL). intros r Hr. rewrite (FLx r Hr). exact (F14 r Hr).
Qed.

End Walk.
End FXG.
