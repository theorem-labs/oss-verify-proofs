(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift BlkDef BlkWantS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlinesD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysAbsentOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmBudKSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32 H_u16 H_bounded.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A05_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A05.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_def_site_stmtOSU deflateTune_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac gzt := try unfold GzCloseM.GZCLOSE_TICKS_S in *; try unfold ArmSpec.GZCLOSE_TICKS_S in *.
 
Local Ltac mfl := lazymatch goal with M : mf _ _ _ |- _ => clear - M end; first [lia | (gzt; lia)].
 
 
Definition SpdFacts5 (P : Prop) : Prop := P.
Definition spd_facts5 (P : Prop) (p : P) : SpdFacts5 P := p.
Local Ltac spdl := try unfold SU_DS_FRAME; try unfold SU_V_OFF; try unfold ARM_STACK_SU;
  lazymatch goal with
  | FB : SpdFacts5 _ |- _ =>
      let h := fresh "HSPD" in
      pose proof FB as h; unfold SpdFacts5 in h;
      try unfold SU_TR_FRAME in h; try unfold SU_DS_FRAME in h; try unfold SU_V_OFF in h; try unfold ARM_STACK_SU in h;
      clear - h; lia
  end.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma SU5_ENTRY_arm : SU5_ENTRY = SU_ARM_ENTRY 5.
Proof. vm_compute. reflexivity. Qed.
Lemma SU5_EXIT_depi : SU5_EXIT = SU_DEPI.
Proof. reflexivity. Qed.

 
Lemma cs_mapC8_5 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.
Lemma presSU_mono5 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.
Lemma hstore_mf0_5 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Definition tune_line5 (g l n c rcx : Z) : list Z :=
  s"def_tune g=" ++ sdecZ g ++ s" l=" ++ sdecZ l ++ s" n=" ++ sdecZ n ++ s" c=" ++ sdecZ c ++ s" rc=" ++ sdecZ rcx ++ nl.
Lemma tune_line5_len : forall g l n c rcx, 1 <= zlength (tune_line5 g l n c rcx) <= 239.
Proof.
  intros g l n c rcx. unfold tune_line5, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length g) as L1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length l) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length n) as L3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length c) as L4.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length rcx) as L5.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5.
  generalize dependent (sdecZ g). generalize dependent (sdecZ l). generalize dependent (sdecZ n). generalize dependent (sdecZ c).
  generalize dependent (sdecZ rcx). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma tune_line5_bytes : forall g l n c rcx, Forall (fun ch => 0 <= ch < 256) (tune_line5 g l n c rcx).
Proof.
  intros g l n c rcx. unfold tune_line5, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma implMD_bind_and5 : forall {A B} (mm : DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (f : A -> DslMonad.MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q1 (P : A * DS -> Prop) Q ms,
  implM psegsUS (mm d) st Q1 ms ->
  tall (fun p : (A * DS) * PState => P (fst p)) (mm d st) ->
  (forall a d' s' ms', Q1 (a, d') s' ms' -> P (a, d') -> implM psegsUS (f a d') s' Q ms') ->
  implM psegsUS (bindD mm f d) st Q ms.
Proof.
  intros A B mm f d st Q1 P Q ms H T K.
  eapply implMD_bind; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.implM_tall_and psegsUS _ st Q1 (fun p => P (fst p)) ms H T)|].
  intros a d' s' ms' [H1 H2]. exact (K a d' s' ms' H1 H2).
Qed.

 
Section Sim5.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variables PAY CFG : Z.
  Lemma u16_two_u8U5 : forall c P,
    H_u16.u16_val c P = U_u8.u8_val c P + 256 * U_u8.u8_val (set_pc c (U_u8.u8_pc c)) P
    /\ H_u16.u16_pc c P = U_u8.u8_pc (set_pc c (U_u8.u8_pc c)).
  Proof using.
    intros c P. unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
    rewrite !(U_u32.u8_val_obyte _ P), !(U_u32.u8_pc_obyte _ P). vmcbn.
    destruct (U_u32.obyte (mv_frame_end c) P (mv_pc c)) as [a pc1]. cbn [fst snd].
    destruct (U_u32.obyte (mv_frame_end c) P pc1) as [b pc2]. cbn [fst snd]. split; reflexivity.
  Qed.
  Lemma u16_simU5 : forall (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    fst (A26D.u16D d) = H_u16.u16_val c (to_bytes (d_prog d))
    /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
    /\ vm_wf (snd (A26D.u16D d)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d (snd (A26D.u16D d)).
  Proof using.
    intros d c R WF. unfold A26D.u16D.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d c R WF) as (A1 & R1 & W1 & K1).
    destruct (A26D.u8D d) as [a d1]. cbn [fst snd] in *.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (A2 & R2 & W2 & K2).
    destruct (A26D.u8D d1) as [b d2]. cbn [fst snd] in *.
    pose proof (u16_two_u8U5 c (to_bytes (d_prog d))) as [EV EP].
    assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
    rewrite EPG in A2. subst a b.
    split; [rewrite EV; reflexivity|].
    split; [| split; [exact W2| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep_trans; [exact K1| exact K2]]].
    rewrite EP. exact R2.
  Qed.
End Sim5.

 
Lemma boundedD258_u16 : forall (d : DS),
  A26D.boundedD 258%N d = ((Z.to_N (fst (A26D.u16D d)) mod 259)%N, snd (A26D.u16D d)).
Proof. intros d. unfold A26D.boundedD. destruct (A26D.u16D d) as [x d1]. reflexivity. Qed.

 
Lemma choiceD128_u8 : forall (d : DS), A26D.choiceD 128%N d = ((Z.to_N (fst (A26D.u8D d)) mod 128)%N, snd (A26D.u8D d)).
Proof. intros d. unfold A26D.choiceD. destruct (A26D.u8D d) as [b d1]. reflexivity. Qed.
Lemma ofN_mod259 : forall x, 0 <= x -> Z.of_N (Z.to_N x mod 259) = x mod 259.
Proof. intros x Hx. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.
Lemma ofN_mod128 : forall x, 0 <= x -> Z.of_N (Z.to_N x mod 128) = x mod 128.
Proof. intros x Hx. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.
Lemma u16_nonneg5 : forall c P, 0 <= H_u16.u16_val c P.
Proof.
  intros c P. destruct (u16_two_u8U5 c P) as [E _]. rewrite E.
  pose proof (U_u8.u8_val_range c P). pose proof (U_u8.u8_val_range (set_pc c (U_u8.u8_pc c)) P). lia.
Qed.

 
Lemma bounded_val258 : forall c P, H_bounded.bounded_val c P 258 = H_u16.u16_val c P mod 259.
Proof. intros c P. unfold H_bounded.bounded_val. rewrite U_u16_SU_proof.cap_clamp_lt by lia. reflexivity. Qed.

Section Pres5.
  Context {rc : runConstT}.
   
  Lemma presSU_store2U5 : forall F st (L : list block) (m m' : mem) (W : Z -> Prop) l h l2 h2,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l -> ATOP <= l2 -> h2 <= ac_sp F - SU_DS_FRAME ->
    munch [(l, h); (l2, h2)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
    presSU F W m m'.
  Proof using.
    intros F st L m m' W l h l2 h2 HP AOK SPL L2 H2B MU WM HW a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold ARM_STACK_SU in ALO.
    split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. cbn.
    unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
    - split; [intros Hin; exact (H2 (HW a Hin))| split; [lia| exact I]].
    - destruct HC as (b & Hb & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
      split; [lia| split; [lia| exact I]].
    - split; [lia| split; [lia| exact I]].
  Qed.
End Pres5.

Section Arm5SU.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable GZCLOSE_STACK_SU : Z.    
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawSU librep srep_def.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
  Hypothesis KILL : KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis Z5S : zstepS 5%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_tune raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK5S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 5%N.
  Hypothesis BKK5S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 5%N.
  Hypothesis WD : want_def_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis DTUNE : deflateTune_siteOSU_stmt librep hp srep_def.
  Hypothesis NOTE : note_siteGSU_stmt.

  

  Lemma tune5_stream_SU :
      forall (F : actxSU),
      forall (d : DS),
      forall (st : PState),
      forall (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (sv : list word),
      forall (loc : list byte),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (m : mem),
      forall (AOK : @suactx_ok rc F),
      forall (c : vmc),
      forall (MI : @MemInvSUc rc librep hp F d st m c),
      forall (DI : dinv d),
      forall (ROOM : arm_room d),
      forall (NB0 : @d_nbits bptr zt zobj d = 0),
      forall (LSV : length sv = 13%nat),
      let SPD : Z := ac_sp F - SU_DS_FRAME in
      forall (SVC : rw_cells psegsUS m (SPD + SU_DS_SAVES_OFF) (@map word cell C8 sv)),
      forall (LOC : rw_cells psegsUS m SPD [CB 248 loc]),
      forall (FC : frm0 fc),
      forall (FS : (28 <= 5)%N -> SysState.sysm_file_size (zt_sys (@d_t bptr zt zobj d)) <= SysState.FILE_MAX /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysAbsentOk.sys_absent_ok (zt_sys (@d_t bptr zt zobj d))),
      forall (GZR : gz_roomSU d),
      forall (XK : ExitKitUS.exit_kitSU m),
      forall (KD0 : @Spec.DslSpec.BlkDef.dblk bptr d),
      forall (LA LBL : list block),
      forall (V : VAT psegsUS m (ac_sp F + SU_V_OFF) c),
      forall (REL : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d c),
      forall (WF : @vm_wf zt zobj d),
      forall (CH : arena_chain psegsUS m (mv_arena c) (@d_arena bptr zt zobj d) LA),
      forall (SCR : scratch_ok m d LA),
      forall (HP : @RHEAP rc st (ac_lb F ++ LA ++ LBL) m),
      forall (C6B : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (LR : librep m d (pws c) LA LBL),
      forall (AEF : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m d),
      forall (SO : stdout_file m (ps_so st)),
      forall (PAY : bytes_at psegsUS m (ac_pay F) (to_bytes (@d_prog bptr zt zobj d))),
      forall (CFG : bytes_at psegsUS m (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d))),
      forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB2 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d) <= ac_pay F),
      forall (IB3 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR : rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d)))]),
      forall (UP : stdout_ptr_cells m),
      forall (UR : prelro_cells0 m),
      forall (SYS : TrampSysStmtSU.sys_cells m (zt_sys (@d_t bptr zt zobj d))),
      forall (SB : sbufs_cellsSU m),
      forall (MEMI : mem_inv psegsUS m),
      forall (ST : stk psegsUS m (ac_lo F) (ac_sp F)),
      forall (AUX : @rauxv_ok rc m (ac_ab F)),
      forall (GZB : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d) g),
      forall (A16 : ac_sp F mod 16 = 0),
      forall (ALO : @ATOP rc <= ac_lo F),
      forall (ALS : ac_lo F + ARM_STACK_SU <= SPD),
      forall (AAB : ac_sp F + SU_TR_FRAME <= ac_ab F),
      forall (AB47 : ac_ab F <= 2 ^ 47),
      forall (INB : @In block (ac_buf F) (ac_lb F)),
      forall (PKC : pk_cfg (ac_k F) = ac_cfg F),
      forall (RM1 : @d_pc bptr zt zobj d <= @d_fe bptr zt zobj d),
      forall (RM2 : @d_alloc_n bptr zt zobj d + ARM_TICKS_MAX < 2 ^ 31),
      forall (RM3 : @d_out_bytes bptr zt zobj d + ARM_OUT_MAX < 2 ^ 62),
      forall (ESPD : SPD + SU_DS_FRAME = ac_sp F),
      forall (ESPD' : SPD + 352 = ac_sp F),
      forall (ALS' : ac_lo F + 65536 <= SPD),
      let frame : list cell := CB 248 loc :: @map word cell C8 sv in
      forall (FRM : rw_cells psegsUS m SPD frame),
      forall (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME),
      forall (w : option ZArmsGen.defh),
      forall (d2 : DS),
      forall (st2 : PState),
      forall (u0 u1 u2 q1 q2 q3 q4 q5 q6 q7 u3 u4 u5 u6 : word),
      forall (FR2 : bvmap 5 word),
      forall (fc2 : bv 32),
      forall (m2 : mem),
      forall (c2 : vmc),
      forall (pv : Z),
      forall (FC2 : frm0 fc2),
      forall (MC2 : @MemInvSUc rc librep hp F d2 st2 m2 c2),
      forall (FRM2 : rw_cells psegsUS m2 SPD frame),
      forall (PR2 : presSU F (hnWinOSU F 0) m m2),
      forall (DI2 : dinv d2),
      forall (MF2 : mf (6 + GzCloseM.GZCLOSE_TICKS_S) d d2),
      forall (WRES : match w with | @Some _ (slot, hnv, z, ds) => 0 < pv < 2 ^ 64 /\ (slot < 16)%N /\ 0 <= hnv < 2 ^ 64 /\ @nthN (handle zobj) slot (@d_h bptr zt zobj d2) (@h_empty zobj) = {| h_kind := K_DEF; h_p := @Some zobj (ZO_def z ds); h_n := hnv |} /\ @nthN Z slot (pws c2) 0 = pv | @None _ => pv = 0 end),
      forall (KD2 : @Spec.DslSpec.BlkDef.dblk bptr d2),
      forall (WK2 : BlkWantS.WK w),
      forall (LA2 LBL2 : list block),
      forall (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c2),
      forall (REL2 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d2 c2),
      forall (WF2 : @vm_wf zt zobj d2),
      forall (CH2 : arena_chain psegsUS m2 (mv_arena c2) (@d_arena bptr zt zobj d2) LA2),
      forall (SCR2 : scratch_ok m2 d2 LA2),
      forall (HP2 : @RHEAP rc st2 (ac_lb F ++ LA2 ++ LBL2) m2),
      forall (CB2 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried),
      forall (LR2 : librep m2 d2 (pws c2) LA2 LBL2),
      forall (AEF2 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m2 d2),
      forall (SO2 : stdout_file m2 (ps_so st2)),
      let P : list byte := to_bytes (@d_prog bptr zt zobj d2) in
      forall (PAY2 : bytes_at psegsUS m2 (ac_pay F) P),
      forall (CFG2 : bytes_at psegsUS m2 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d2))),
      forall (IB12 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F),
      forall (IB32 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d2)))]),
      forall (UP2 : stdout_ptr_cells m2),
      forall (UR2 : prelro_cells0 m2),
      forall (SYS2 : TrampSysStmtSU.sys_cells m2 (zt_sys (@d_t bptr zt zobj d2))),
      forall (SB2 : sbufs_cellsSU m2),
      forall (MEMI2 : mem_inv psegsUS m2),
      forall (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)),
      forall (AUX2 : @rauxv_ok rc m2 (ac_ab F)),
      forall (GZB2 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d2) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d2) g),
      forall (WFC2 : vmc_wf c2),
      forall (PRE2 : U_u8.u8_pre (ac_sp F + SU_V_OFF) c2 P),
      forall (PPOS2 : 0 < ac_pay F),
      forall (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc),
      forall (F1 : mv_prog c2 = ac_pay F),
      forall (F2 : mv_prog_len c2 = @zlength Z (@d_prog bptr zt zobj d2)),
      forall (F3 : mv_pc c2 = @d_pc bptr zt zobj d2),
      forall (F4 : mv_op_off c2 = @d_op_off bptr zt zobj d2),
      forall (F5 : mv_frame_end c2 = @d_fe bptr zt zobj d2),
      forall (Frest : mv_cfg c2 = ac_cfg F /\ mv_cfg_len c2 = @zlength Z (@d_cfg bptr zt zobj d2) /\ mv_repeats c2 = @d_repeats bptr zt zobj d2 /\ mv_terse c2 = zb (@d_terse bptr zt zobj d2) /\ mv_step_max c2 = @d_step_max bptr zt zobj d2 /\ mv_budget c2 = @d_budget bptr zt zobj d2 /\ mv_steps c2 = @d_steps bptr zt zobj d2 /\ mv_n_ok c2 = @d_n_ok bptr zt zobj d2 /\ mv_n_liberr c2 = @d_n_liberr bptr zt zobj d2 /\ mv_n_skip c2 = @d_n_skip bptr zt zobj d2 /\ mv_saw_liberr c2 = zb (@d_saw_liberr bptr zt zobj d2) /\ mv_last_rc c2 = @d_last_rc bptr zt zobj d2 /\ mv_n_chk c2 = @d_n_chk bptr zt zobj d2 /\ mv_n_fail c2 = @d_n_fail bptr zt zobj d2 /\ mv_failed c2 = zb (@d_failed bptr zt zobj d2) /\ mv_alloc_base c2 = @d_alloc_base bptr zt zobj d2 /\ mv_out_bytes c2 = @d_out_bytes bptr zt zobj d2 /\ mv_out_written c2 = @d_out_written bptr zt zobj d2 /\ mv_digest c2 = @d_digest bptr zt zobj d2 /\ mv_rng c2 = @d_rng bptr zt zobj d2 /\ mv_live c2 = @d_live bptr zt zobj d2 /\ @hs_rel zobj hp (@d_h bptr zt zobj d2) (mv_h c2) /\ mv_bits c2 = @d_bits bptr zt zobj d2 /\ mv_nbits c2 = @d_nbits bptr zt zobj d2),
      forall (PB2 : u8ro psegsUS m2 (mv_prog c2) P),
      forall (PVR : 0 <= pv < 2 ^ 64),
      forall (PC2 : @d_pc bptr zt zobj d2 <= @d_fe bptr zt zobj d2),
      forall (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F),
      forall (STL2 : stk psegsUS m2 (ac_lo F) SPD),
      forall (STH2 : stk psegsUS m2 SPD (ac_sp F)),
      forall (z1 z11 z12 z13 z14 z15 : word),
      forall (m3 : mem),
      forall (MU3 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m2 m3),
      forall (WM3 : wmono psegsUS m2 m3),
      forall (MI3 : mem_inv psegsUS m3),
      let c3 : vmc := set_pc c2 (H_u16.u16_pc c2 P) in
      forall (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3),
      forall (PB3 : u8ro psegsUS m3 (mv_prog c2) P),
      forall (STL3 : stk psegsUS m3 (ac_lo F) SPD),
      forall (UV3 : (A26D.u16D d2).1 = H_u16.u16_val c2 P),
      let d3 : DS := (A26D.u16D d2).2 in
      forall (REL3 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3),
      forall (WF3 : @vm_wf zt zobj d3),
      forall (K3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d2 d3),
      forall (E3P : @d_prog bptr zt zobj d3 = @d_prog bptr zt zobj d2),
      forall (E3C : @d_cfg bptr zt zobj d3 = @d_cfg bptr zt zobj d2),
      forall (E3F : @d_fe bptr zt zobj d3 = @d_fe bptr zt zobj d2),
      forall (E3H : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2),
      forall (E3T : @d_t bptr zt zobj d3 = @d_t bptr zt zobj d2),
      forall (E3A : @d_arena bptr zt zobj d3 = @d_arena bptr zt zobj d2),
      forall (E3B : @d_blocks bptr zt zobj d3 = @d_blocks bptr zt zobj d2),
      forall (E3S : @d_sched32 bptr zt zobj d3 = @d_sched32 bptr zt zobj d2),
      forall (E3N : @d_alloc_n bptr zt zobj d3 = @d_alloc_n bptr zt zobj d2),
      forall (E3OB : @d_out_bytes bptr zt zobj d3 = @d_out_bytes bptr zt zobj d2),
      forall (E3OW : @d_out_written bptr zt zobj d3 = @d_out_written bptr zt zobj d2),
      forall (E3DG : @d_digest bptr zt zobj d3 = @d_digest bptr zt zobj d2),
      forall (E3TE : @d_terse bptr zt zobj d3 = @d_terse bptr zt zobj d2),
      forall (EST3 : @d_steps bptr zt zobj d3 = @d_steps bptr zt zobj d2),
      forall (MF3 : mf 0 d2 d3),
      forall (DI3 : dinv d3),
      forall (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)),
      forall (MC3 : @MemInvSUc rc librep hp F d3 st2 m3 c3),
      forall (PR23 : presSU F (fun a : Z => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m2 m3),
      forall (FRM3 : rw_cells psegsUS m3 SPD frame),
      forall (LA3 LBL3 : list block),
      forall (V3x : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c3),
      forall (REL3x : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d3 c3),
      forall (WF3x : @vm_wf zt zobj d3),
      forall (CH3 : arena_chain psegsUS m3 (mv_arena c3) (@d_arena bptr zt zobj d3) LA3),
      forall (SCR3 : scratch_ok m3 d3 LA3),
      forall (HP3 : @RHEAP rc st2 (ac_lb F ++ LA3 ++ LBL3) m3),
      forall (CB3 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried),
      forall (LR3 : librep m3 d3 (pws c3) LA3 LBL3),
      forall (AEF3 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m3 d3),
      forall (SO3 : stdout_file m3 (ps_so st2)),
      forall (PAY3 : bytes_at psegsUS m3 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d3))),
      forall (CFG3 : bytes_at psegsUS m3 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d3))),
      forall (IB13 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB23 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d3) <= ac_pay F),
      forall (IB33 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR3 : rw_cells psegsUS m3 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d3)))]),
      forall (UP3 : stdout_ptr_cells m3),
      forall (UR3 : prelro_cells0 m3),
      forall (SYS3 : TrampSysStmtSU.sys_cells m3 (zt_sys (@d_t bptr zt zobj d3))),
      forall (SB3 : sbufs_cellsSU m3),
      forall (MEMI3 : mem_inv psegsUS m3),
      forall (ST3x : stk psegsUS m3 (ac_lo F) (ac_sp F)),
      forall (AUX3 : @rauxv_ok rc m3 (ac_ab F)),
      forall (GZB3 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d3) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d3) g),
      forall (WFC3 : vmc_wf c3),
      forall (PRE3 : U_u8.u8_pre (ac_sp F + SU_V_OFF) c3 P),
      forall (PPOS3 : 0 < ac_pay F),
      forall (PTOP3 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d3) <= @ATOP rc),
      forall (PC3 : @d_pc bptr zt zobj d3 <= @d_fe bptr zt zobj d3),
      forall (STL3x : stk psegsUS m3 (ac_lo F) SPD),
      forall (STH3 : stk psegsUS m3 SPD (ac_sp F)),
      forall (z2 z21 z22 z23 z24 z25 : word),
      forall (m4 : mem),
      forall (MU4 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m3 m4),
      forall (WM4 : wmono psegsUS m3 m4),
      forall (MI4 : mem_inv psegsUS m4),
      let c4 : vmc := set_pc c3 (H_u16.u16_pc c3 P) in
      forall (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4),
      forall (PB4 : u8ro psegsUS m4 (mv_prog c3) P),
      forall (STL4 : stk psegsUS m4 (ac_lo F) SPD),
      forall (UV4 : (A26D.u16D d3).1 = H_u16.u16_val c3 P),
      let d4 : DS := (A26D.u16D d3).2 in
      forall (REL4 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4),
      forall (WF4 : @vm_wf zt zobj d4),
      forall (K4 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d3 d4),
      forall (E4P : @d_prog bptr zt zobj d4 = @d_prog bptr zt zobj d3),
      forall (E4C : @d_cfg bptr zt zobj d4 = @d_cfg bptr zt zobj d3),
      forall (E4F : @d_fe bptr zt zobj d4 = @d_fe bptr zt zobj d3),
      forall (E4H : @d_h bptr zt zobj d4 = @d_h bptr zt zobj d3),
      forall (E4T : @d_t bptr zt zobj d4 = @d_t bptr zt zobj d3),
      forall (E4A : @d_arena bptr zt zobj d4 = @d_arena bptr zt zobj d3),
      forall (E4B : @d_blocks bptr zt zobj d4 = @d_blocks bptr zt zobj d3),
      forall (E4S : @d_sched32 bptr zt zobj d4 = @d_sched32 bptr zt zobj d3),
      forall (E4N : @d_alloc_n bptr zt zobj d4 = @d_alloc_n bptr zt zobj d3),
      forall (E4OB : @d_out_bytes bptr zt zobj d4 = @d_out_bytes bptr zt zobj d3),
      forall (E4OW : @d_out_written bptr zt zobj d4 = @d_out_written bptr zt zobj d3),
      forall (E4DG : @d_digest bptr zt zobj d4 = @d_digest bptr zt zobj d3),
      forall (E4TE : @d_terse bptr zt zobj d4 = @d_terse bptr zt zobj d3),
      forall (EST4 : @d_steps bptr zt zobj d4 = @d_steps bptr zt zobj d3),
      forall (MF4 : mf 0 d3 d4),
      forall (DI4 : dinv d4),
      forall (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)),
      forall (MC4 : @MemInvSUc rc librep hp F d4 st2 m4 c4),
      forall (PR34 : presSU F (fun a : Z => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m3 m4),
      forall (FRM4 : rw_cells psegsUS m4 SPD frame),
      forall (LA4 LBL4 : list block),
      forall (V4x : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c4),
      forall (REL4x : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d4 c4),
      forall (WF4x : @vm_wf zt zobj d4),
      forall (CH4 : arena_chain psegsUS m4 (mv_arena c4) (@d_arena bptr zt zobj d4) LA4),
      forall (SCR4 : scratch_ok m4 d4 LA4),
      forall (HP4 : @RHEAP rc st2 (ac_lb F ++ LA4 ++ LBL4) m4),
      forall (CB4 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried),
      forall (LR4 : librep m4 d4 (pws c4) LA4 LBL4),
      forall (AEF4 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m4 d4),
      forall (SO4 : stdout_file m4 (ps_so st2)),
      forall (PAY4 : bytes_at psegsUS m4 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d4))),
      forall (CFG4 : bytes_at psegsUS m4 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d4))),
      forall (IB14 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB24 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d4) <= ac_pay F),
      forall (IB34 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d4) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d4)))]),
      forall (UP4 : stdout_ptr_cells m4),
      forall (UR4 : prelro_cells0 m4),
      forall (SYS4 : TrampSysStmtSU.sys_cells m4 (zt_sys (@d_t bptr zt zobj d4))),
      forall (SB4 : sbufs_cellsSU m4),
      forall (MEMI4 : mem_inv psegsUS m4),
      forall (ST4x : stk psegsUS m4 (ac_lo F) (ac_sp F)),
      forall (AUX4 : @rauxv_ok rc m4 (ac_ab F)),
      forall (GZB4 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d4) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d4) g),
      forall (WFC4 : vmc_wf c4),
      forall (PRE4 : U_u8.u8_pre (ac_sp F + SU_V_OFF) c4 P),
      forall (PPOS4 : 0 < ac_pay F),
      forall (PTOP4 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d4) <= @ATOP rc),
      forall (PC4 : @d_pc bptr zt zobj d4 <= @d_fe bptr zt zobj d4),
      forall (STL4x : stk psegsUS m4 (ac_lo F) SPD),
      forall (STH4 : stk psegsUS m4 SPD (ac_sp F)),
      forall (z3 z31 z32 z33 z34 z35 : word),
      forall (m5 : mem),
      forall (MU5 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m4 m5),
      forall (WM5 : wmono psegsUS m4 m5),
      forall (MI5 : mem_inv psegsUS m5),
      let c5 : vmc := set_pc c4 (H_u16.u16_pc c4 P) in
      forall (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
      forall (PB5 : u8ro psegsUS m5 (mv_prog c4) P),
      forall (STL5 : stk psegsUS m5 (ac_lo F) SPD),
      forall (UV5 : (A26D.u16D d4).1 = H_u16.u16_val c4 P),
      let d5 : DS := (A26D.u16D d4).2 in
      forall (REL5 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
      forall (WF5 : @vm_wf zt zobj d5),
      forall (K5 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d4 d5),
      forall (E5P : @d_prog bptr zt zobj d5 = @d_prog bptr zt zobj d4),
      forall (E5C : @d_cfg bptr zt zobj d5 = @d_cfg bptr zt zobj d4),
      forall (E5F : @d_fe bptr zt zobj d5 = @d_fe bptr zt zobj d4),
      forall (E5H : @d_h bptr zt zobj d5 = @d_h bptr zt zobj d4),
      forall (E5T : @d_t bptr zt zobj d5 = @d_t bptr zt zobj d4),
      forall (E5A : @d_arena bptr zt zobj d5 = @d_arena bptr zt zobj d4),
      forall (E5B : @d_blocks bptr zt zobj d5 = @d_blocks bptr zt zobj d4),
      forall (E5S : @d_sched32 bptr zt zobj d5 = @d_sched32 bptr zt zobj d4),
      forall (E5N : @d_alloc_n bptr zt zobj d5 = @d_alloc_n bptr zt zobj d4),
      forall (E5OB : @d_out_bytes bptr zt zobj d5 = @d_out_bytes bptr zt zobj d4),
      forall (E5OW : @d_out_written bptr zt zobj d5 = @d_out_written bptr zt zobj d4),
      forall (E5DG : @d_digest bptr zt zobj d5 = @d_digest bptr zt zobj d4),
      forall (E5TE : @d_terse bptr zt zobj d5 = @d_terse bptr zt zobj d4),
      forall (EST5 : @d_steps bptr zt zobj d5 = @d_steps bptr zt zobj d4),
      forall (MF5 : mf 0 d4 d5),
      forall (DI5 : dinv d5),
      forall (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)),
      forall (MC5 : @MemInvSUc rc librep hp F d5 st2 m5 c5),
      forall (PR45 : presSU F (fun a : Z => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m4 m5),
      forall (FRM5 : rw_cells psegsUS m5 SPD frame),
      forall (LA5 LBL5 : list block),
      forall (V5x : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c5),
      forall (REL5x : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d5 c5),
      forall (WF5x : @vm_wf zt zobj d5),
      forall (CH5 : arena_chain psegsUS m5 (mv_arena c5) (@d_arena bptr zt zobj d5) LA5),
      forall (SCR5 : scratch_ok m5 d5 LA5),
      forall (HP5 : @RHEAP rc st2 (ac_lb F ++ LA5 ++ LBL5) m5),
      forall (CB5 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried),
      forall (LR5 : librep m5 d5 (pws c5) LA5 LBL5),
      forall (AEF5 : @aef_cells zt zobj psegsUS PAEF_BLOCK PAEF_EXT m5 d5),
      forall (SO5 : stdout_file m5 (ps_so st2)),
      forall (PAY5 : bytes_at psegsUS m5 (ac_pay F) (to_bytes (@d_prog bptr zt zobj d5))),
      forall (CFG5 : bytes_at psegsUS m5 (ac_cfg F) (to_bytes (@d_cfg bptr zt zobj d5))),
      forall (IB15 : blk_addr (ac_buf F) <= ac_cfg F),
      forall (IB25 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d5) <= ac_pay F),
      forall (IB35 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d5) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
      forall (ERR5 : rw_cells psegsUS m5 RERRNO [C4 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d5)))]),
      forall (UP5 : stdout_ptr_cells m5),
      forall (UR5 : prelro_cells0 m5),
      forall (SYS5 : TrampSysStmtSU.sys_cells m5 (zt_sys (@d_t bptr zt zobj d5))),
      forall (SB5 : sbufs_cellsSU m5),
      forall (MEMI5 : mem_inv psegsUS m5),
      forall (ST5x : stk psegsUS m5 (ac_lo F) (ac_sp F)),
      forall (AUX5 : @rauxv_ok rc m5 (ac_ab F)),
      forall (GZB5 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d5) (@h_empty zobj)) = @Some zobj (ZO_gz g) -> GzBoundS.gz_runU (@d_steps bptr zt zobj d5) g),
      forall (WFC5 : vmc_wf c5),
      forall (PRE5 : U_u8.u8_pre (ac_sp F + SU_V_OFF) c5 P),
      forall (PPOS5 : 0 < ac_pay F),
      forall (PTOP5 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d5) <= @ATOP rc),
      forall (PC5 : @d_pc bptr zt zobj d5 <= @d_fe bptr zt zobj d5),
      forall (y11 y12 y13 : word),
      forall (m6 : mem),
      forall (MU6 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m5 m6),
      forall (WM6 : wmono psegsUS m5 m6),
      forall (MI6 : mem_inv psegsUS m6),
      let c6 : vmc := set_pc c5 (U_u8.u8_pc c5) in
      forall (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c6),
      forall (PB6 : u8ro psegsUS m6 (mv_prog c5) P),
      forall (UB6 : (A26D.u8D d5).1 = U_u8.u8_val c5 P),
      let d6 : DS := (A26D.u8D d5).2 in
      forall (REL6 : @vm_rel zt zobj hp (ac_pay F) (ac_cfg F) d6 c6),
      forall (WF6 : @vm_wf zt zobj d6),
      forall (K6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.dkeep d5 d6),
      forall (E6P : @d_prog bptr zt zobj d6 = @d_prog bptr zt zobj d5),
      forall (E6C : @d_cfg bptr zt zobj d6 = @d_cfg bptr zt zobj d5),
      forall (E6F : @d_fe bptr zt zobj d6 = @d_fe bptr zt zobj d5),
      forall (E6H : @d_h bptr zt zobj d6 = @d_h bptr zt zobj d5),
      forall (E6T : @d_t bptr zt zobj d6 = @d_t bptr zt zobj d5),
      forall (E6A : @d_arena bptr zt zobj d6 = @d_arena bptr zt zobj d5),
      forall (E6B : @d_blocks bptr zt zobj d6 = @d_blocks bptr zt zobj d5),
      forall (E6S : @d_sched32 bptr zt zobj d6 = @d_sched32 bptr zt zobj d5),
      forall (E6N : @d_alloc_n bptr zt zobj d6 = @d_alloc_n bptr zt zobj d5),
      forall (E6OB : @d_out_bytes bptr zt zobj d6 = @d_out_bytes bptr zt zobj d5),
      forall (E6OW : @d_out_written bptr zt zobj d6 = @d_out_written bptr zt zobj d5),
      forall (E6DG : @d_digest bptr zt zobj d6 = @d_digest bptr zt zobj d5),
      forall (E6TE : @d_terse bptr zt zobj d6 = @d_terse bptr zt zobj d5),
      forall (PS6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d5 d6),
      forall (EST6 : @d_steps bptr zt zobj d6 = @d_steps bptr zt zobj d5),
      forall (MF6 : mf 0 d5 d6),
      forall (DI6 : dinv d6),
      forall (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)),
      forall (MC6 : @MemInvSUc rc librep hp F d6 st2 m6 c6),
      forall (PR56 : presSU F (fun a : Z => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m5 m6),
      forall (FRM6 : rw_cells psegsUS m6 SPD frame),
      forall (B5R : 0 <= U_u8.u8_val c5 P < 256),
      let gv : Z := H_u16.u16_val c2 P mod 259 in
      forall (GB : 0 <= gv < 259),
      let lv : Z := H_u16.u16_val c3 P mod 259 in
      forall (LB : 0 <= lv < 259),
      let nv : Z := H_u16.u16_val c4 P mod 259 in
      forall (NB : 0 <= nv < 259),
      forall (PR06 : presSU F (winArmSU F) m m6),
      forall (MF06 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 0) d d6),
      forall (SPD16 : SPD mod 16 = 0),
      forall (LO6 : rw_cells psegsUS m6 SPD [CB 248 loc]),
      forall (SV6 : rw_cells psegsUS m6 (SPD + SU_DS_SAVES_OFF) (@map word cell C8 sv)),
      forall ch : Z, pv <> 0 -> ch = U_u8.u8_val c5 P mod 128 + 1 -> evt psegsUS (fun ms' : machine_state => @implM PState psegsUS (Z * DS) (match w with | @Some _ (slot, hn, z, ds) => let '(ds', rc0) := DeflateApi2.deflateTune_m ds gv lv nv (1 + U_u8.u8_val c5 P mod 128) in @ZArmsGen.hstore PState bptr slot K_DEF (ZO_def z ds') hn;;; @znote PState bptr ps_so set_so_ps (s "def_tune g=" ++ sdecZ gv ++ s " l=" ++ sdecZ lv ++ s " n=" ++ sdecZ nv ++ s " c=" ++ sdecZ (1 + U_u8.u8_val c5 P mod 128) ++ s " rc=" ++ sdecZ rc0 ++ nl);;; @ret PState bptr zt zobj Z (ZArmsD.rc_okZ rc0) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end d6) st2 (@arm_postSU rc librep hp F 5 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR (Z_to_bv 64 SU5_RET_TUNE) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) u0 u1 u2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 ch) (Z_to_bv 64 pv) (Z_to_bv 64 gv) (Z_to_bv 64 lv) (Z_to_bv 64 nv) (Z_to_bv 64 ch) z35 q6 q7 (Z_to_bv 64 gv) (Z_to_bv 64 pv) (Z_to_bv 64 lv) (Z_to_bv 64 nv) s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) FR2 (Z_to_bv 64 AddrUS.f_deflateTune) fc2 (@None word) m6 (seg_rom psegsUS)).
  Proof using DTUNE LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_DEF LR_VM LR_ZSTRM LR_ZTINV NOTE.
    intros F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SPD SVC LOC FC FS GZR XK KD0 LA LBL V REL WF CH SCR HP C6B LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZB A16 ALO ALS AAB AB47 INB PKC RM1 RM2 RM3 ESPD ESPD' ALS' frame FRM FRS w d2 st2 u0 u1 u2 q1 q2 q3 q4 q5 q6 q7 u3 u4 u5 u6 FR2 fc2 m2 c2 pv FC2 MC2 FRM2 PR2 DI2 MF2 WRES KD2 WK2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 P PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZB2 WFC2 PRE2 PPOS2 PTOP2 F1 F2 F3 F4 F5 Frest PB2 PVR PC2 PLO2 STL2 STH2 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 c3 V3 PB3 STL3 UV3 d3 REL3 WF3 K3 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE EST3 MF3 DI3 ST3 MC3 PR23 FRM3 LA3 LBL3 V3x REL3x WF3x CH3 SCR3 HP3 CB3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3x AUX3 GZB3 WFC3 PRE3 PPOS3 PTOP3 PC3 STL3x STH3 z2 z21 z22 z23 z24 z25 m4 MU4 WM4 MI4 c4 V4 PB4 STL4 UV4 d4 REL4 WF4 K4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE EST4 MF4 DI4 ST4 MC4 PR34 FRM4 LA4 LBL4 V4x REL4x WF4x CH4 SCR4 HP4 CB4 LR4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4x AUX4 GZB4 WFC4 PRE4 PPOS4 PTOP4 PC4 STL4x STH4 z3 z31 z32 z33 z34 z35 m5 MU5 WM5 MI5 c5 V5 PB5 STL5 UV5 d5 REL5 WF5 K5 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE EST5 MF5 DI5 ST5 MC5 PR45 FRM5 LA5 LBL5 V5x REL5x WF5x CH5 SCR5 HP5 CB5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5x AUX5 GZB5 WFC5 PRE5 PPOS5 PTOP5 PC5 y11 y12 y13 m6 MU6 WM6 MI6 c6 V6 PB6 UB6 d6 REL6 WF6 K6 E6P E6C E6F E6H E6T E6A E6B E6S E6N E6OB E6OW E6DG E6TE PS6 EST6 MF6 DI6 ST6 MC6 PR56 FRM6 B5R gv GB lv LB nv NB PR06 MF06 SPD16 LO6 SV6.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. pose proof (spd_facts5 _ (conj ESPD' (conj ALS' (conj ALO (conj AL (conj AH (conj AAB (conj AB47 A16)))))))) as FBX.
      intros ch PNZ Ech.
      destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; exact (PNZ WRES)].
      destruct WRES as (PVP & SLT & HNR & NTH & PWSL).
      apply evt_done. cbn beta iota zeta.
      assert (ECH : ch = 1 + U_u8.u8_val c5 P mod 128) by (clear - Ech; lia). clear Ech. subst ch.
      pose proof (Z.mod_pos_bound (U_u8.u8_val c5 P) 128 ltac:(lia)) as CBR.
      set (cv := 1 + U_u8.u8_val c5 P mod 128) in *.
       
      lazymatch goal with |- context [DeflateApi2.deflateTune_m ?a ?b ?cc ?dd ?ee] =>
        destruct (DeflateApi2.deflateTune_m a b cc dd ee) as [ds' rcv] eqn:ET end.
      cbv beta iota.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implMD_modify_bind. cbv beta.
      change (sd_h d6 (set_nthN slot (d_h d6) {| h_kind := K_DEF; h_p := Some (ZO_def z ds'); h_n := hnv |}))
        with (LibRepDef_r2.def_slot_set d6 slot z ds' hnv).
      set (d7 := LibRepDef_r2.def_slot_set d6 slot z ds' hnv) in *.
      assert (NTH6 : nthN slot (d_h d6) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
        by (rewrite E6H, E5H, E4H, E3H; exact NTH).
      assert (PWSL6 : nthN slot (pws c6) 0 = pv) by exact PWSL.
      assert (KD6 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk d6)
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_eqh d2 d6 KD2); rewrite E6H, E5H, E4H, E3H; reflexivity).
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      rewrite <- PWSL6.
      eapply evt_cut.
      { eapply (DTUNE LR_SLOT_DEF LR_BLKS LR_ZTINV LR_HP_SOME LR_HP_NZ LR_ZSTRM F d6 st2 m6 c6 slot z ds hnv gv lv nv cv SPD frame).
        all: try first [ exact AOK | exact MC6 | exact DI6 | exact KD6 | exact FRM6 | exact SPD16 | exact SLT | exact NTH6 | exact FC2 ].
        all: try (unfold SU5_RET_TUNE; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity).
        all: try (rewrite FRS; spdl).
        all: first [ spdl
                   | (unfold DEFLATETUNE_DEPTH_SU; spdl)
                   | (unfold cv; clear - GB LB NB CBR; repeat split; lia)
                   | (idtac "UNSOLVED-DTUNE"; match goal with |- ?G => idtac G end; fail 1) ]. }
      cbv beta. intros ms7 PO7. unfold dtune_postOSU in PO7. rewrite ET in PO7.
      destruct PO7 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc7 & m7 & -> & FC7 & RCR
                       & MC7 & DI7 & PR67 & FRM7).
      fold d7 in MC7, DI7.
      apply evt_done.
      assert (MF07 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 0 + 0) d d7).
      { eapply mf_trans; [exact MF06| exact (hstore_mf0_5 _ _ _ _ MF6)| |]. all: mfl. }
      assert (PC7 : d_pc d7 <= d_fe d7)
        by (pose proof (mf_pc _ _ _ MF07) as X1; pose proof (mf_fe _ _ _ MF07) as X2; clear - X1 X2; lia).
      assert (OB7 : d_out_bytes d7 + 239 * 2 < 2^63).
      { pose proof (mf_out_bytes _ _ _ MF07) as OBX. clear - OBX RM2 RM3. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. gzt. lia. }
      rewrite (ret_pc_even SU5_RET_TUNE) by (unfold SU5_RET_TUNE; cbn; lia).
       
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
      eapply (su5_s6 _ m7 FR2 fc7).
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2
                  F SPD d7 st2 m7 c6 ZF_def_tune_g (tune_line5 gv lv nv cv rcv) [PA_i gv; PA_i lv; PA_i nv; PA_i cv; PA_i rcv]
                  AddrUS.a_dsl_step_35 [] frame);
          [ exact AOK
          | exact MC7
          | exact FRM7
          | rewrite FRS; spdl
          | exact SPD16
          | spdl
          | unfold SU_VNOTE_DEPTH; spdl
          | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_TR_FRAME in AAB; spdl
          | vm_compute; reflexivity
          | cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.args_static OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Pf_iface.arg_static app];
            split; [apply SU_A15_lib.arg_i_ofSU; clear - GB; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; clear - LB; lia|];
            split; [apply SU_A15_lib.arg_i_ofSU; clear - NB; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; unfold cv; clear - CBR; lia|];
            split; [apply SU_A15_lib.arg_i_ofSU; exact RCR| exact I]
          | unfold tune_line5, nl; apply U_zlinesD.zline_def_tune;
            first [exact RCR | (clear - GB; lia) | (clear - LB; lia) | (clear - NB; lia) | (unfold cv; clear - CBR; lia)]
          | vm_compute; reflexivity
          | apply tune_line5_len
          | apply tune_line5_bytes
          | unfold zlength; cbn [length Z.of_nat]; spdl
          | clear - OB7; lia
          | exact FC7 ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR78 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
      set (l1 := tune_line5 gv lv nv cv rcv) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply tune_line5_len).
      assert (MF78 : mf 1 d7 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d7))
        by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC7]).
      set (d8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l1 d7) in *.
      rewrite (ret_pc_even SU5_RET_NOTE) by (unfold SU5_RET_NOTE; cbn; lia).
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_mono5; [| exact PR78]; intros a X; left; exact X].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| eapply presSU_mono5; [| exact PR67]; intros a X; left; exact X].
        exact PR06. }
      assert (MF08 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 0 + 0 + 1) d d8).
      { eapply mf_trans; [exact MF07| exact MF78| |]. all: mfl. }
      assert (AF8 : arm_frame d d8) by (eapply mf_arm_frame; [exact MF08| vm_compute; discriminate]).
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8]. cbn [cells_size csize Nat.add] in SV8.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV8 by (unfold SU_DS_SAVES_OFF; lia).
       
      apply implMD_ret.
      eapply (su5_s7 _ rcv m8 FR8 fc8); [exact RCR|].
      replace (if rcv =? 0 then 0 else 1) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rcv)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; reflexivity).
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ; destruct (rcv =? Z_OK); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC8|].
      split; [exact SV8|].
      split; [exact LO8|].
      split; [exact PR08|].
      exact AF8.
  Qed.

   
  Theorem tune5_SU_A :ArmBudKSU.arm_stmtSUxK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 5%N.
  Proof using DTUNE GZS_LE HPUT KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_DEF LR_VM LR_ZSTRM LR_ZTINV NOTE WD Z5S.
    unfold ArmBudKSU.arm_stmtSUxK.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR XK KD0.
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.    
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    assert (ESPD' : SPD + 352 = ac_sp F) by exact ESPD.
    assert (ALS' : ac_lo F + 65536 <= SPD) by exact ALS.
    pose proof (spd_facts5 _ (conj ESPD' (conj ALS' (conj ALO (conj AL (conj AH (conj AAB (conj AB47 A16)))))))) as FBX.
    set (frame := CB 248 loc :: map C8 sv).
    assert (FRM : rw_cells psegsUS m SPD frame).
    { subst frame. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC|]. exact SVC. }
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_5, LSV. reflexivity. }
     
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 5%N d) with (zstepS 5%N d).
    rewrite Z5S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_tune.
    rewrite <- SU5_ENTRY_arm. unfold wz in *.
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply (su5_s0 _ m FR fc).
    apply evt_done.
    eapply (implMD_bind_and5 _ _ _ _ _ (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk (snd r) /\ BlkWantS.WK (fst r))).
    { assert (WDD : WD_DEPTH_SU GZCLOSE_STACK_SU <= 65536).
      { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
        unfold WD_DEPTH_SU, WD_FRAME_SU, HPUT_DEPTH_SU, KILL_STACK_SU.
        lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
          assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
        apply Z.leb_le in CV. lia. }
      eapply (WD KILL HPUT LR_HP_NZ LR_FA_READY F SPD frame d st m c 0).
      all: first [ exact AOK | exact MI | exact FRM | exact DI | exact FC | exact RM1
                 | (left; reflexivity)
                 | (rewrite FRS; unfold SU_DS_FRAME in *; lia)
                 | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_SU in *; lia)
                 | (unfold ZD_TICKS_SU, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | exact (proj2 (proj2 XK))
                 | (clear - RM2; try unfold GzCloseM.GZCLOSE_TICKS_S; try unfold ArmSpec.GZCLOSE_TICKS_S;
                    try unfold ARM_TICKS_MAX in RM2; lia)
                 | (idtac "UNSOLVED-WD"; match goal with |- ?G => idtac G end; fail 1) ]. }
    { exact (BlkWantS.dT_want_def_blk raw_malloc raw_free ps_so set_so_ps d st KD0). }
    cbv beta. intros w d2 st2 ms2 PO2 [KD2 WK2]. cbn [fst snd] in KD2, WK2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & _ & WRES).
    rewrite (ret_pc_even SU5_RET_WD) by (unfold SU5_RET_WD; cbn; lia).
    unfold wz in *.
     
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_bounded _ _) (A26D.boundedD 258%N));
      [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_bounded _ _) (A26D.boundedD 258%N));
      [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_bounded _ _) (A26D.boundedD 258%N));
      [intros st0; apply A26D.dsl_bounded_run|]. cbv beta.
    eapply (SU_A15_lib.implMD_run_bindSU (DslPrimD.dsl_choice _) (A26D.choiceD 128%N));
      [intros st0; apply A26D.dsl_choice_run|]. cbv beta zeta.
    rewrite !boundedD258_u16. cbn [fst snd].
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                       & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTRm2] | _ => idtac end.    
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d2 st2 m2 c2 LA2 LBL2 AOK V2 REL2 WF2 CH2 HP2 IB12 IB22 IB32) as (WFC2 & PRE2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & F2 & F3 & F4 & F5 & Frest).
    set (P := to_bytes (d_prog d2)) in *.
    assert (PB2 : u8ro psegsUS m2 (mv_prog c2) P) by (rewrite F1; unfold u8ro; subst P; exact PAY2).
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
    assert (PLO2 : mv_prog c2 + mv_prog_len c2 <= ac_lo F).
    { pose proof PRE2 as (_ & _ & _ & _ & PL2 & _). rewrite F1, <- PL2. subst P.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. unfold zlength in PTOP2. lia. }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.implM_prefix'.
    eapply su5_s1.
    destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) ST2 ltac:(spdl)) as [STL2 STH2].
    eapply evt_cut; [eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof SPD (ac_sp F + SU_V_OFF) c2 P 258 (ac_lo F) m2);
                     [exact V2| exact PB2| exact MEMI2| exact PRE2| lia| exact STL2| spdl| spdl| exact PLO2]|].
    cbv beta. intros ms3 (z1 & z11 & z12 & z13 & z14 & z15 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3 & STL3).
    rewrite (ret_pc_even SU5_RET_B1) by (unfold SU5_RET_B1; cbn; lia).
     
    pose proof (u16_simU5 hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (UV3 & REL3 & WF3 & K3). fold P in UV3, REL3.
    pose proof K3 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (EST3 : d_steps (snd (A26D.u16D d2)) = d_steps d2).
    { unfold A26D.u16D. pose proof (SU_A15_lib.u8D_stepsSU d2) as X1. destruct (A26D.u8D d2) as [ub1 ue1]. cbn [snd] in X1.
      pose proof (SU_A15_lib.u8D_stepsSU ue1) as X2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in X2 |- *. congruence. }
    assert (MD3 : mf 0 d2 (snd (A26D.u16D d2)) /\ dinv (snd (A26D.u16D d2))).
    { unfold A26D.u16D. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d2) as S1.
      destruct (A26D.u8D d2) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S1 PC2) as M1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S1 PC2 DI2) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep ue1) as S2.
      destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans;
              [exact M1| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD3 as [MF3 DI3].
    set (d3 := snd (A26D.u16D d2)) in *.
    set (c3 := set_pc c2 (H_u16.u16_pc c2 P)) in *.
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL3| eapply stk_transport_disjoint; [exact STH2| exact MU3| exact WM3|]| spdl].
      cbn. split; [spdl| split; [spdl| exact I]]. }
    assert (MC3 : MemInvSUc librep hp F d3 st2 m3 c3).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d3 st2 m2 m3
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c2 c3);
        try eassumption; try reflexivity; try exact (Z.eq_le_incl _ _ (eq_sym EST3)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; spdl. }
    assert (PR23 : presSU F (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m2 m3).
    { eapply (presSU_store2U5 F st2 (LA2 ++ LBL2) m2 m3 (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24)
                (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) (SPD - 32) SPD);
        [exact HP2| exact AOK| spdl| spdl| spdl| exact MU3| exact WM3| intros a Ha; exact Ha]. }
    assert (FRM3 : rw_cells psegsUS m3 SPD frame).
    { eapply rw_cells_transport; [exact FRM2| exact MU3| exact WM3|]. rewrite FRS. cbn [disjoint_from]. repeat split; spdl. }
     
    pose proof MC3 as (LA3 & LBL3 & V3x & REL3x & WF3x & CH3 & SCR3 & HP3 & CB3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3x & AUX3 & GZB3).
    lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTRm3] | _ => idtac end.    
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d3 st2 m3 c3 LA3 LBL3 AOK V3x REL3x WF3x CH3 HP3 IB13 IB23 IB33) as (WFC3 & PRE3 & PPOS3 & PTOP3).
    rewrite E3P in PRE3. fold P in PRE3.
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); lia).
    eapply su5_s2.
    destruct (stk_split psegsUS m3 (ac_lo F) SPD (ac_sp F) ST3 ltac:(spdl)) as [STL3x STH3].
    eapply evt_cut; [eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof SPD (ac_sp F + SU_V_OFF) c3 P 258 (ac_lo F) m3);
                     [exact V3| exact PB3| exact MI3| exact PRE3| lia| exact STL3x| spdl| spdl| exact PLO2]|].
    cbv beta. intros ms4 (z2 & z21 & z22 & z23 & z24 & z25 & m4 & -> & MU4 & WM4 & MI4 & V4 & PB4 & STL4).
    rewrite (ret_pc_even SU5_RET_B2) by (unfold SU5_RET_B2; cbn; lia).
    pose proof (u16_simU5 hp (ac_pay F) (ac_cfg F) d3 c3 REL3 WF3) as (UV4 & REL4 & WF4 & K4).
    rewrite E3P in UV4, REL4. fold P in UV4, REL4.
    pose proof K4 as (E4P & E4C & E4F & E4H & E4T & E4A & E4B & E4S & E4N & E4OB & E4OW & E4DG & E4TE).
    assert (EST4 : d_steps (snd (A26D.u16D d3)) = d_steps d3).
    { unfold A26D.u16D. pose proof (SU_A15_lib.u8D_stepsSU d3) as X1. destruct (A26D.u8D d3) as [ub1 ue1]. cbn [snd] in X1.
      pose proof (SU_A15_lib.u8D_stepsSU ue1) as X2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in X2 |- *. congruence. }
    assert (MD4 : mf 0 d3 (snd (A26D.u16D d3)) /\ dinv (snd (A26D.u16D d3))).
    { unfold A26D.u16D. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d3) as S1.
      destruct (A26D.u8D d3) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S1 PC3) as M1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S1 PC3 DI3) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep ue1) as S2.
      destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans;
              [exact M1| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD4 as [MF4 DI4].
    set (d4 := snd (A26D.u16D d3)) in *.
    set (c4 := set_pc c3 (H_u16.u16_pc c3 P)) in *.
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL4| eapply stk_transport_disjoint; [exact STH3| exact MU4| exact WM4|]| spdl].
      cbn. split; [spdl| split; [spdl| exact I]]. }
    assert (MC4 : MemInvSUc librep hp F d4 st2 m4 c4).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st2 m3 m4
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c3 c4);
        try eassumption; try reflexivity; try exact (Z.eq_le_incl _ _ (eq_sym EST4)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; spdl. }
    assert (PR34 : presSU F (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m3 m4).
    { eapply (presSU_store2U5 F st2 (LA3 ++ LBL3) m3 m4 (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24)
                (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) (SPD - 32) SPD);
        [exact HP3| exact AOK| spdl| spdl| spdl| exact MU4| exact WM4| intros a Ha; exact Ha]. }
    assert (FRM4 : rw_cells psegsUS m4 SPD frame).
    { eapply rw_cells_transport; [exact FRM3| exact MU4| exact WM4|]. rewrite FRS. cbn [disjoint_from]. repeat split; spdl. }
     
    pose proof MC4 as (LA4 & LBL4 & V4x & REL4x & WF4x & CH4 & SCR4 & HP4 & CB4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34
                       & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4x & AUX4 & GZB4).
    lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTRm4] | _ => idtac end.    
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d4 st2 m4 c4 LA4 LBL4 AOK V4x REL4x WF4x CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    rewrite E4P, E3P in PRE4. fold P in PRE4.
    assert (PC4 : d_pc d4 <= d_fe d4) by (pose proof (mf_pc _ _ _ MF4); pose proof (mf_fe _ _ _ MF4); lia).
    eapply su5_s3.
    destruct (stk_split psegsUS m4 (ac_lo F) SPD (ac_sp F) ST4 ltac:(spdl)) as [STL4x STH4].
    eapply evt_cut; [eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof SPD (ac_sp F + SU_V_OFF) c4 P 258 (ac_lo F) m4);
                     [exact V4| exact PB4| exact MI4| exact PRE4| lia| exact STL4x| spdl| spdl| exact PLO2]|].
    cbv beta. intros ms5 (z3 & z31 & z32 & z33 & z34 & z35 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & STL5).
    rewrite (ret_pc_even SU5_RET_B3) by (unfold SU5_RET_B3; cbn; lia).
    pose proof (u16_simU5 hp (ac_pay F) (ac_cfg F) d4 c4 REL4 WF4) as (UV5 & REL5 & WF5 & K5).
    rewrite E4P, E3P in UV5, REL5. fold P in UV5, REL5.
    pose proof K5 as (E5P & E5C & E5F & E5H & E5T & E5A & E5B & E5S & E5N & E5OB & E5OW & E5DG & E5TE).
    assert (EST5 : d_steps (snd (A26D.u16D d4)) = d_steps d4).
    { unfold A26D.u16D. pose proof (SU_A15_lib.u8D_stepsSU d4) as X1. destruct (A26D.u8D d4) as [ub1 ue1]. cbn [snd] in X1.
      pose proof (SU_A15_lib.u8D_stepsSU ue1) as X2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in X2 |- *. congruence. }
    assert (MD5 : mf 0 d4 (snd (A26D.u16D d4)) /\ dinv (snd (A26D.u16D d4))).
    { unfold A26D.u16D. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d4) as S1.
      destruct (A26D.u8D d4) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S1 PC4) as M1.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S1 PC4 DI4) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep ue1) as S2.
      destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans;
              [exact M1| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD5 as [MF5 DI5].
    set (d5 := snd (A26D.u16D d4)) in *.
    set (c5 := set_pc c4 (H_u16.u16_pc c4 P)) in *.
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { eapply stk_merge; [exact STL5| eapply stk_transport_disjoint; [exact STH4| exact MU5| exact WM5|]| spdl].
      cbn. split; [spdl| split; [spdl| exact I]]. }
    assert (MC5 : MemInvSUc librep hp F d5 st2 m5 c5).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st2 m4 m5
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c4 c5);
        try eassumption; try reflexivity; try exact (Z.eq_le_incl _ _ (eq_sym EST5)).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.wbelow. repeat constructor; cbn; spdl. }
    assert (PR45 : presSU F (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m4 m5).
    { eapply (presSU_store2U5 F st2 (LA4 ++ LBL4) m4 m5 (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24)
                (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) (SPD - 32) SPD);
        [exact HP4| exact AOK| spdl| spdl| spdl| exact MU5| exact WM5| intros a Ha; exact Ha]. }
    assert (FRM5 : rw_cells psegsUS m5 SPD frame).
    { eapply rw_cells_transport; [exact FRM4| exact MU5| exact WM5|]. rewrite FRS. cbn [disjoint_from]. repeat split; spdl. }
     
    pose proof MC5 as (LA5 & LBL5 & V5x & REL5x & WF5x & CH5 & SCR5 & HP5 & CB5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25 & IB35
                       & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5x & AUX5 & GZB5).
    lazymatch type of GZB5 with _ /\ _ => destruct GZB5 as [GZB5 ASTRm5] | _ => idtac end.    
    pose proof (SU_A15_lib.u8_pre_ofSU hp F d5 st2 m5 c5 LA5 LBL5 AOK V5x REL5x WF5x CH5 HP5 IB15 IB25 IB35) as (WFC5 & PRE5 & PPOS5 & PTOP5).
    rewrite E5P, E4P, E3P in PRE5. fold P in PRE5.
    assert (PC5 : d_pc d5 <= d_fe d5) by (pose proof (mf_pc _ _ _ MF5); pose proof (mf_fe _ _ _ MF5); lia).
    eapply su5_s4.
    eapply evt_cut; [eapply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c5 P m5); [exact V5| exact PB5| exact MI5| exact PRE5]|].
    cbv beta. intros ms6 (y11 & y12 & y13 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6).
    rewrite (ret_pc_even SU5_RET_U8) by (unfold SU5_RET_U8; cbn; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d5 c5 REL5 WF5) as (UB6 & REL6 & WF6 & K6).
    rewrite E5P, E4P, E3P in UB6. fold P in UB6.
    pose proof K6 as (E6P & E6C & E6F & E6H & E6T & E6A & E6B & E6S & E6N & E6OB & E6OW & E6DG & E6TE).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d5) as PS6.
    pose proof (SU_A15_lib.u8D_stepsSU d5) as EST6.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS6 PC5) as MF6.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS6 PC5 DI5) as DI6.
    set (d6 := snd (A26D.u8D d5)) in *.
    set (c6 := set_pc c5 (U_u8.u8_pc c5)) in *.
    assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6| cbn; split; [spdl| exact I]]. }
    destruct (SU_A15_lib.s15_minv_storeSU librep hp LR_FRAME LR_VM F d5 d6 st2 m5 m6 c5 c6
                (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) AOK MC5 MU6 WM6 MI6 ST6
                ltac:(spdl) ltac:(lia) V6 REL6 WF6 eq_refl eq_refl
                E6A E6H E6T E6B E6P E6C E6S E6N EST6) as [MC6 PR56].
    assert (FRM6 : rw_cells psegsUS m6 SPD frame).
    { eapply rw_cells_transport; [exact FRM5| exact MU6| exact WM6|]. rewrite FRS. cbn [disjoint_from]. repeat split; spdl. }
     
    rewrite choiceD128_u8. cbn [fst snd]. change (snd (A26D.u8D d5)) with d6.
    rewrite UV3, UV4, UV5, UB6.
    rewrite !ofN_mod259 by apply u16_nonneg5.
    rewrite ofN_mod128 by (pose proof (U_u8.u8_val_range c5 P); lia).
    rewrite !bounded_val258.
    pose proof (U_u8.u8_val_range c5 P) as B5R.
    pose proof (Z.mod_pos_bound (H_u16.u16_val c2 P) 259 ltac:(lia)) as GB.
    pose proof (Z.mod_pos_bound (H_u16.u16_val c3 P) 259 ltac:(lia)) as LB.
    pose proof (Z.mod_pos_bound (H_u16.u16_val c4 P) 259 ltac:(lia)) as NB.
    set (gv := H_u16.u16_val c2 P mod 259) in *.
    set (lv := H_u16.u16_val c3 P mod 259) in *.
    set (nv := H_u16.u16_val c4 P mod 259) in *.
     
    assert (PR06 : presSU F (winArmSU F) m m6).
    { assert (PRV : forall m0 m1, presSU F (fun a => ac_sp F + SU_V_OFF + 16 <= a < ac_sp F + SU_V_OFF + 24) m0 m1 ->
                                  presSU F (winArmSU F) m0 m1).
      { intros m0 m1 X. eapply presSU_mono5; [| exact X]. intros a Ha. left. unfold winVSU, SU_V_OFF in *. lia. }
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact (PRV _ _ PR56)].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact (PRV _ _ PR45)].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact (PRV _ _ PR34)].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [| exact (PRV _ _ PR23)].
      eapply presSU_mono5; [| exact PR2]. intros a [X|[X _]]; [left; exact X| exfalso; apply X; reflexivity]. }
    assert (MF06 : mf (6 + GzCloseM.GZCLOSE_TICKS_S + 0 + 0 + 0 + 0) d d6).
    { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MF2| exact MF3| |]| exact MF4| |]| exact MF5| |]| exact MF6| |].
      all: mfl. }
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; lia).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6]. cbn [cells_size csize Nat.add] in SV6.
    replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
     
    eapply (su5_s5 _ pv (U_u8.u8_val c5 P) m6 FR2 fc2); [exact PVR| exact B5R| |].
    -  
      intros PV0.
      destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
      apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
      assert (AF6 : arm_frame d d6) by (eapply mf_arm_frame; [exact MF06| vm_compute; discriminate]).
      unfold arm_postSU. cbv beta iota.
      do 30 eexists. eexists.
      split; [reflexivity|].
      split; [exact FC2|].
      split; [unfold DSL_SKIP; lia|].
      split; [exists c6; exact MC6|].
      split; [exact SV6|].
      split; [exact LO6|].
      split; [exact PR06|].
      exact AF6.
    -  
      { exact (tune5_stream_SU F d st ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m AOK c MI DI ROOM NB0 LSV SVC LOC FC FS GZR XK KD0 LA LBL V REL WF CH SCR HP C6B LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB MEMI ST AUX GZB A16 ALO ALS AAB AB47 INB PKC RM1 RM2 RM3 ESPD ESPD' ALS' FRM FRS w d2 st2 u0 u1 u2 q1 q2 q3 q4 q5 q6 q7 u3 u4 u5 u6 FR2 fc2 m2 c2 pv FC2 MC2 FRM2 PR2 DI2 MF2 WRES KD2 WK2 LA2 LBL2 V2 REL2 WF2 CH2 SCR2 HP2 CB2 LR2 AEF2 SO2 PAY2 CFG2 IB12 IB22 IB32 ERR2 UP2 UR2 SYS2 SB2 MEMI2 ST2 AUX2 GZB2 WFC2 PRE2 PPOS2 PTOP2 F1 F2 F3 F4 F5 Frest PB2 PVR PC2 PLO2 STL2 STH2 z1 z11 z12 z13 z14 z15 m3 MU3 WM3 MI3 V3 PB3 STL3 UV3 REL3 WF3 K3 E3P E3C E3F E3H E3T E3A E3B E3S E3N E3OB E3OW E3DG E3TE EST3 MF3 DI3 ST3 MC3 PR23 FRM3 LA3 LBL3 V3x REL3x WF3x CH3 SCR3 HP3 CB3 LR3 AEF3 SO3 PAY3 CFG3 IB13 IB23 IB33 ERR3 UP3 UR3 SYS3 SB3 MEMI3 ST3x AUX3 GZB3 WFC3 PRE3 PPOS3 PTOP3 PC3 STL3x STH3 z2 z21 z22 z23 z24 z25 m4 MU4 WM4 MI4 V4 PB4 STL4 UV4 REL4 WF4 K4 E4P E4C E4F E4H E4T E4A E4B E4S E4N E4OB E4OW E4DG E4TE EST4 MF4 DI4 ST4 MC4 PR34 FRM4 LA4 LBL4 V4x REL4x WF4x CH4 SCR4 HP4 CB4 LR4 AEF4 SO4 PAY4 CFG4 IB14 IB24 IB34 ERR4 UP4 UR4 SYS4 SB4 MEMI4 ST4x AUX4 GZB4 WFC4 PRE4 PPOS4 PTOP4 PC4 STL4x STH4 z3 z31 z32 z33 z34 z35 m5 MU5 WM5 MI5 V5 PB5 STL5 UV5 REL5 WF5 K5 E5P E5C E5F E5H E5T E5A E5B E5S E5N E5OB E5OW E5DG E5TE EST5 MF5 DI5 ST5 MC5 PR45 FRM5 LA5 LBL5 V5x REL5x WF5x CH5 SCR5 HP5 CB5 LR5 AEF5 SO5 PAY5 CFG5 IB15 IB25 IB35 ERR5 UP5 UR5 SYS5 SB5 MEMI5 ST5x AUX5 GZB5 WFC5 PRE5 PPOS5 PTOP5 PC5 y11 y12 y13 m6 MU6 WM6 MI6 V6 PB6 UB6 REL6 WF6 K6 E6P E6C E6F E6H E6T E6A E6B E6S E6N E6OB E6OW E6DG E6TE PS6 EST6 MF6 DI6 ST6 MC6 PR56 FRM6 B5R GB LB NB PR06 MF06 SPD16 LO6 SV6). }
  Qed.

   
  Theorem SU_A05_proof : SU_A05.SU_A05_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK5S BKK5S DTUNE GZS_LE HPUT KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_SLOT_DEF LR_VM LR_ZSTRM LR_ZTINV NOTE WD Z5S.
    unfold SU_A05.SU_A05_stmt.
    exact (ArmBudKSU.arm_stmtSUxB_ofK zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp
             (fun _ => True) 5%N (fun _ _ _ _ _ => I) tune5_SU_A BK5S BKK5S).
  Qed.
End Arm5SU.
