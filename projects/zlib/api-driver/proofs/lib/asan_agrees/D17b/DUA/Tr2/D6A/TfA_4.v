(*                     (                    ): r2 port of         D17b/D6A/TfA_4.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows,      speed, proof structure only (About of every declaration compared with the plain build): a text-local lia that tries the unguarded relevance prune first (                    ); each destruct with two symbolic runs split into one run per sentence, goal order kept (                            ); the run's side closer as its own sentence after each run, its alternatives tried hits first (profile), the 11-15 list kept after them (               ); statements and proofs otherwise as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 4: detect_data_type's head:
   +0x84 .. strm->data_type == Z_UNKNOWN (+0xbc) or not (+0x3ac), and the black-list         On ASan the block_mask loop
   is unrolled into 23        of dyn_ltree[n].Freq (n = 0 .. 6, 14 .. 25, 28 .. 31), each behind its shadow check: the
   first nonzero one goes to +0x39c (Z_BINARY), all zero go on to +0x398 (the white list). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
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
                    eapply (CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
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
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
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
Definition KPA : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EVar 34); (21, EVar 35); (23, ELit 2147450880);
   (8, EAdd (EVar 32) (ELit 5912)); (24, EAdd (EVar 32) (ELit 2047)); (19, EAdd (EVar 32) (ELit 2506));
   (2, EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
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

(* ---------------- +0x84: s->strm->data_type == Z_UNKNOWN ? ---------------- *)
Definition DR (R : bvmap 5 word) : Prop :=
  getr R 10 = zw TM /\ getr R 12 = zw (TM / 2 ^ 3 + 2147450880).

Definition dC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0xbc)); (addr! (AddrA.f__tr_flush_block + 0x3ac))] [].

Lemma d0A : forall regs m1 m X dt,
  FI m1 m X -> KR regs -> cell s6a_segs m TM 4 dt -> - 2 ^ 31 <= dt < 2 ^ 31 -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x84)) : word) m s6a_rom)
           (mkst R (if dt =? 2 then ((waddr! (AddrA.f__tr_flush_block + 0xbc)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x3ac)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X dt HF HK Cdt0 Hdt Hbufp. open_fi HF.
  destruct HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (TfA_1.fi_shzT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZT.
  pose proof (tfa_rM HH) as HRT. pose proof (tfa_rMs HH) as HRTs. rewrite shadow_of_div in HRTs.
  pose proof (ubt_strm8 _ _ (tfa_ub HH)) as HT8.
  assert (Cdt : cell s6a_segs m TM 4 (dt mod 2 ^ 32)).
  { apply (SymAux.cell_mod s6a_segs m _ 4%nat dt); [exact Cdt0|]. cbn [Z.of_nat Z.mul Pos.mul]. rewrite Z.mod_mod by lia. reflexivity. }
  clear Cdt0.
  assert (Hdt' : 0 <= dt mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
  pose proof (dsl_strm _ _ _ _ _ _ _ _ Hsc) as Cstrm. replace (S + 0) with S in Cstrm by lia.
  remember (dt mod 2 ^ 32) as dt' eqn:Edt'.
  pose proof HAT as HATu. unfold amem_rng, SHB, HIGHMEM_LO in HATu.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  destruct (Z.eqb_spec dt 2) as [Cd|Cd].
  2: run dC 20%nat [true; false; true] [RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 38)] KPA [S; last; len; bufp; SP; p_strm p; dt'] X; try (intros Hne2; apply Cd; rewrite Edt' in Hne2; exact (proj1 (TFB6u_3.szwrap32_u64_is2 dt Hdt) Hne2)).
  all: run_post.
  1: run dC 20%nat [true; false; false] [RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EVar 38)] KPA [S; last; len; bufp; SP; p_strm p; dt'] X; try (rewrite Edt'; apply (proj2 (TFB6u_3.szwrap32_u64_is2 dt Hdt)); exact Cd).
  all: run_post.
  all: lazymatch goal with
       | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
           exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
           split; [unfold DR; bt_regs_of HR Hfr | bt_fr_weak Hfr]
       end.
Qed.

Definition pC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0xd8)); (addr! (AddrA.f__tr_flush_block + 0xf8));
   (addr! (AddrA.f__tr_flush_block + 0x118)); (addr! (AddrA.f__tr_flush_block + 0x138));
   (addr! (AddrA.f__tr_flush_block + 0x158)); (addr! (AddrA.f__tr_flush_block + 0x178));
   (addr! (AddrA.f__tr_flush_block + 0x198)); (addr! (AddrA.f__tr_flush_block + 0x1b8));
   (addr! (AddrA.f__tr_flush_block + 0x1d8)); (addr! (AddrA.f__tr_flush_block + 0x1f8));
   (addr! (AddrA.f__tr_flush_block + 0x218)); (addr! (AddrA.f__tr_flush_block + 0x238));
   (addr! (AddrA.f__tr_flush_block + 0x258)); (addr! (AddrA.f__tr_flush_block + 0x278));
   (addr! (AddrA.f__tr_flush_block + 0x298)); (addr! (AddrA.f__tr_flush_block + 0x2b8));
   (addr! (AddrA.f__tr_flush_block + 0x2d8)); (addr! (AddrA.f__tr_flush_block + 0x2f8));
   (addr! (AddrA.f__tr_flush_block + 0x318)); (addr! (AddrA.f__tr_flush_block + 0x338));
   (addr! (AddrA.f__tr_flush_block + 0x358)); (addr! (AddrA.f__tr_flush_block + 0x378));
   (addr! (AddrA.f__tr_flush_block + 0x398)); (addr! (AddrA.f__tr_flush_block + 0x39c))] [].

Definition PRP : list (Z * expr) := KPA ++ [(10, EAdd (EVar 37) (ELit 88)); (12, EAdd (EShr (EAdd (EVar 37) (ELit 88)) 3) (ELit 2147450880))].

Local Ltac probe_post HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      split; [unfold DR; bt_regs_of HR Hfr | bt_fr_weak Hfr]
  end.

(*       0: +0xbc .. dyn_ltree[0].Freq; then +0xd8 or +0x39c *)
Lemma probe0A : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 -> 0 <= arr_get (ds_dyn_ltree_fc X) 0 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xbc)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 0 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0xd8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 0) 0) as [E|E].
  2: run pC 12%nat [false; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 0))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [false; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 0))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.


Lemma probeA_1 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 1 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xd8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 1 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0xf8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 1) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 1))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 1))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_2 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 2 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xf8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 2 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x118)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 2) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 2))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 2))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_3 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 3 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x118)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 3 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x138)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 3) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 3))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 3))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_4 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 4 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x138)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 4 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x158)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 4) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 4))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 4))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_5 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 5 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x158)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 5 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x178)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 5) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 5))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 5))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_6 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 6 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x178)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 6 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x198)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 6) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 6))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 6))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_7 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 14 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x198)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 14 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x1b8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 14) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 14))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 14))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_8 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 15 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1b8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 15 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x1d8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 15) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 15))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 15))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_9 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 16 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1d8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 16 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x1f8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 16) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 16))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 16))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_10 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 17 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1f8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 17 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x218)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 17) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 17))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 17))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_11 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 18 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x218)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 18 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x238)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 18) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 18))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 18))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.
End Walk.
End FXG.
