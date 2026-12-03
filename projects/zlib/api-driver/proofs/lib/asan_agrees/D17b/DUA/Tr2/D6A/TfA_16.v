(*                     (                    ): r2 port of         D17b/D6A/TfA_16.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows,      speed edition, proof structure only (About of every declaration compared with the published plain edition): a text-local lia that tries the unguarded relevance prune first (                    ); the side closer's alternatives tried hits first (TfA_4's profile; the 11-15 list kept after them;                 ); statements and proofs otherwise as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 16: the small blocks around the calls:
   the three build_tree set-ups (gA), the stored block's call set-up (stb1A, +0xc10), the three init_block set-ups
   (ibgA: after _tr_stored_block, after either compress_block) and the three tests of last after init_block (ltA: to
   bi_windup at +0x13ac, or the epilogue at +0x14e8), with the registers the tail needs (KRW). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_4.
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
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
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


(* the registers the tail needs: S, last, &opt_len, &bi_valid, the shadow base, the frame *)
Definition KRW (R : bvmap 5 word) : Prop :=
  getr R 9 = zw S /\ getr R 18 = zw last /\ getr R 8 = zw (S + 5912) /\ getr R 22 = zw (S + 5940)
  /\ getr R 23 = zw 2147450880 /\ getr R 2 = zw SP.
Definition KPW : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (8, EAdd (EVar 32) (ELit 5912)); (22, EAdd (EVar 32) (ELit 5940));
   (23, ELit 2147450880); (2, EVar 36)].

Definition cC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [AddrA.f_build_tree; AddrA.f__tr_stored_block; AddrA.f_init_block; (addr! (AddrA.f__tr_flush_block + 0x13ac));
   (addr! (AddrA.f__tr_flush_block + 0x1510))] [].

Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).

(* the build_tree calls: +0x3ac (dyn_ltree), +0x3b8 (dyn_dtree), +0x840 (bl_tree) *)
Lemma gA : forall (pc : word) (off : Z) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrA.f__tr_flush_block + 0x3ac)) : word) /\ off = 857 /\ ra' = (addr! (AddrA.f__tr_flush_block + 0x3b8)))
  \/ (pc = ((waddr! (AddrA.f__tr_flush_block + 0x3b8)) : word) /\ off = 881 /\ ra' = (addr! (AddrA.f__tr_flush_block + 0x3c4)))
  \/ (pc = ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word) /\ off = 905 /\ ra' = (addr! (AddrA.f__tr_flush_block + 0x84c))) ->
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R ((waddr! AddrA.f_build_tree) : word) m s6a_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2047 + off) /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros pc off ra' regs m1 m X Hcase HF HK Hbufp. open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  destruct Hcase as [(-> & -> & ->)|[(-> & -> & ->)|(-> & -> & ->)]];
    (run cC 10%nat NoDirs NoReads TfA_4.KPA [S; last; len; bufp; SP] X;
     lazymatch goal with
     | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
         exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
         split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]
     end).
Qed.

(* +0xc10: the stored block's arguments, the call *)
Lemma stb1A : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 22 = zw (S + 5940) -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xc10)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_stored_block) : word) m s6a_rom)
    /\ KR R /\ getr R 22 = zw (S + 5940) /\ getr R 10 = zw S /\ getr R 11 = zw bufp /\ getr R 12 = zw len
    /\ getr R 13 = zw last /\ getr R 1 = zw (addr! (AddrA.f__tr_flush_block + 0xc24))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK P22 Hbufp. open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  run cC 10%nat NoDirs NoReads TfA_4.KPA [S; last; len; bufp; SP] X.
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      repeat (split; [bt_reg1 HR Hfr|]); bt_fr_weak Hfr
  end.
Qed.

(* the init_block calls: after _tr_stored_block (+0xc24), after the static compress_block (+0xe4c), after the dynamic
   one (+0x13a0) *)
Lemma ibgA : forall (pc : word) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrA.f__tr_flush_block + 0xc24)) : word) /\ ra' = (addr! (AddrA.f__tr_flush_block + 0xc2c)))
  \/ (pc = ((waddr! (AddrA.f__tr_flush_block + 0xe4c)) : word) /\ ra' = (addr! (AddrA.f__tr_flush_block + 0xe54)))
  \/ (pc = ((waddr! (AddrA.f__tr_flush_block + 0x13a0)) : word) /\ ra' = (addr! (AddrA.f__tr_flush_block + 0x13a8))) ->
  FI m1 m X -> KRW regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R ((waddr! AddrA.f_init_block) : word) m s6a_rom)
    /\ KRW R /\ getr R 10 = zw S /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof.
  intros pc ra' regs m1 m X Hcase HF HK Hbufp. open_fi HF.
  destruct HK as (K8 & K9 & K18 & K22 & K23 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  destruct Hcase as [(-> & ->)|[(-> & ->)|(-> & ->)]];
    (run cC 8%nat NoDirs NoReads KPW [S; last; len; bufp; SP] X;
     lazymatch goal with
     | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
         exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr|];
         split; [bt_reg1 HR Hfr|]; split; [bt_reg1 HR Hfr | bt_fr_weak Hfr]
     end).
Qed.

Definition LPC : word :=
  if last =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x1510)) : word)
  else ((waddr! (AddrA.f__tr_flush_block + 0x13ac)) : word).

(* after init_block: the test of last *)
Lemma ltA : forall (pc : word) regs m1 m X,
  pc = ((waddr! (AddrA.f__tr_flush_block + 0xc2c)) : word) \/ pc = ((waddr! (AddrA.f__tr_flush_block + 0xe54)) : word)
  \/ pc = ((waddr! (AddrA.f__tr_flush_block + 0x13a8)) : word) ->
  FI m1 m X -> KRW regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs pc m s6a_rom) (mkst R LPC m s6a_rom)
    /\ KRW R /\ (forall r : reg, reg_in r ([] : list reg) = false -> getr R r = getr regs r).
Proof.
  intros pc regs m1 m X Hcase HF HK Hbufp. open_fi HF.
  destruct HK as (K8 & K9 & K18 & K22 & K23 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen. unfold LPC.
  destruct (Z.eqb_spec last 0) as [El|El]; destruct Hcase as [->|[->| ->]].
  - run cC 8%nat [false] NoReads KPW [S; last; len; bufp; SP] X.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
  - run cC 8%nat [false] NoReads KPW [S; last; len; bufp; SP] X.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
  - run cC 8%nat [true] NoReads KPW [S; last; len; bufp; SP] X.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
  - run cC 8%nat [true] NoReads KPW [S; last; len; bufp; SP] X.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
  - run cC 8%nat [true] NoReads KPW [S; last; len; bufp; SP] X.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
  - run cC 8%nat [false] NoReads KPW [S; last; len; bufp; SP] X.
    lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold KRW; bt_regs_of HR Hfr | bt_fr_weak Hfr] end.
Qed.

End Walk.
End FXG.
