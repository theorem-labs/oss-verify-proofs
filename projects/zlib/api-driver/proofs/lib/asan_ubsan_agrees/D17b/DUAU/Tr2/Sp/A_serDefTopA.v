(*                         (                   ;                ): NEW AU text, tree path D17b/DUAU/Tr2/Sp/A_serDefTopA.v.
   SD helpers (the K_DEF twin of A_serInfTopA; that text's window / kobjA / keep lemmas are reused):
     [kerr_lowA]: z_errmsg's 9 texts lie in [img_lo, d_fa_n - 32), checked once by computation over ErrMsgsA.errp_rdA
       (as A_serInfTopA.kmsg_lowA);
     [kd_prc_okA]: deflatePending's rc on a stream that passes deflateStateCheck is not Z_STREAM_ERROR;
     [kd_gd_rcvA]: deflateGetDictionary's rc is Z_OK or Z_STREAM_ERROR;
     [kd_tail_outA]: the K_DEF body's two outside facts (A_serDefA.kd_body_stmt l.61-65), as A_serInfTopA.ki_tail_outA;
     [kd_kstr_defA]: strm->msg of a deflate stream (ZdRepA.zmsg_defA: Z_NULL, or ERR_MSG err read from z_errmsg) at
       ENT's memory: the kit's kstrA at mp = ma mod 2 ^ 64 (the field holds Z_to_bv 64 ma, the same word), from ERRMSGS
       and A_errmsgbA.errmsgb_A, and the head's message option.
   Statements                   *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Prelim AsanCtrl AsanEmbed Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA RtCellsHeapA Callee6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmtA ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA A_serKeptA A_serCallA A_vnvA A_serWrapA A_serKcallA NoteKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serKstrA A_errmsgbA ErrMsgsA A_notemsgS A_msgbA A_serInfTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** z_errmsg's texts lie below the dsl.c statics band *)
Definition kerr_lowb : bool :=
  forallb (fun err =>
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errp_rdA err with
    | Some p => (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <=? p)
                && (p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR err)) + 1 + 8
                    <=? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_n - 32)
    | None => false
    end)
    (map (fun k => Z.of_nat k - 6) (seq 0 9)).

Lemma kerr_lowb_true : kerr_lowb = true.
Proof. vm_compute. reflexivity. Qed.

Lemma kerr_lowA : forall err p, -6 <= err <= 2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p -> 0 <= p < 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo <= p
  /\ p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR err)) + 1 + 8
     <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_n - 32.
Proof.
  intros err p R C P64. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errp_rdA_cell err p C P64) as E.
  pose proof kerr_lowb_true as B. unfold kerr_lowb in B. rewrite forallb_forall in B.
  specialize (B err (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errs_inA err R)). rewrite E in B.
  apply andb_true_iff in B as [B1 B2]. apply Z.leb_le in B1, B2. split; lia.
Qed.

(** deflatePending's rc on a stream that passes deflateStateCheck *)
Lemma kd_prc_okA : forall ds prc pend bits,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds = false ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (prc, pend, bits) ->
  prc <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR.
Proof.
  intros ds prc pend bits CK E.
  assert (P : prc = fst (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds))) by (rewrite E; reflexivity).
  subst prc. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m. rewrite CK.
  destruct (negb _); cbv; intro HH; discriminate HH.
Qed.

(** deflateGetDictionary's rc is Z_OK or Z_STREAM_ERROR *)
Lemma kd_gd_rcvA : forall ds rcv (d : list Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateGetDictionary_m ds = (rcv, d) -> -2^31 <= rcv < 2^31.
Proof.
  intros ds rcv d E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateGetDictionary_m in E.
  repeat match type of E with context [if ?c then _ else _] => destruct c end; injection E as E1 _; rewrite <- E1;
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_STREAM_ERROR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_OK; lia.
Qed.

(** the stream and its blocks lie below the floor lo (A_serInfTopA.ki_apartA's deflate twin) *)
Lemma kd_apartA : forall (Lm : N -> option ablk3) pv (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) lo (sp : word),
  pv + 112 <= lo ->
  (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> Lm b = Some blk ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk <= lo) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA Lm pv ds lo sp.
Proof.
  intros Lm pv ds lo sp P1 HL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.strm_ivlsA.
  constructor; [right; cbn [fst snd]; lia|].
  apply Forall_forall. intros iv Hiv. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdDeflRepA.blk_ivlsA in Hiv.
  apply in_flat_map in Hiv as (b & Hb & Hiv). destruct (Lm b) as [blk|] eqn:E; [|destruct Hiv].
  destruct Hiv as [<-|[]]. right. cbn [fst snd]. exact (HL b blk Hb E).
Qed.

Section SerDefTopA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (** dsl.c's ihdr (the tables' 48 cells) misses the K bodies' window and ENT's window *)
  Lemma kd_ihdr_outA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock)
      (S SPF lo W1 F0 x : Z),
    A_serCallA.ser_geoA L RNG LB1 S SPF lo W1 -> 0 <= W1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA x ->
    outside (A_serWrapA.ser_kwinA L lo S SPF F0) x /\ (forall SP0, outside (A_vnvA.vnv_entW L lo SP0) x).
  Proof.
    intros L RNG LB1 S SPF lo W1 F0 x G W0 ABK Hx.
    destruct G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.ihdr_rangeA in Hx.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ in ABK, FKR.
    unfold HIGHMEM_LO in SH.
    split.
    - unfold A_serWrapA.ser_kwinA, kownW, A_vnvA.vnv_entW. cbn [app outside].
      rewrite !A_minvA.shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
      clear - Hx ABK FKR LOA AL AH LOW SPH W0 LOI SH. repeat split; try exact I; Z.div_mod_to_equations; lia.
    - intros SP0. unfold A_vnvA.vnv_entW. cbn [outside].
      rewrite !A_minvA.shadow_of_div. unfold SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ.
      clear - Hx FKR LOA AL AH LOI. repeat split; try exact I; Z.div_mod_to_equations; lia.
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** the K_DEF body's two outside facts (A_serDefA.kd_body_stmt l.61-65) *)
  Lemma kd_tail_outA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S SPF lo W1 F0 : Z) (m1 : mem) (x : Z),
    A_serCallA.ser_geoA L RNG (A_serWrapA.fkb1A F0 :: LB) S SPF lo W1 -> 0 <= W1 ->
    AHEAPa L RNG st (A_serWrapA.fkb1A F0 :: LB) m1 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    0 <= x < 2^64 -> A_serKeptA.ser_keptA LB (A_serWrapA.ser_kwinA L lo S SPF F0) x ->
    outside [(F0 + 64, F0 + 68); (F0 + 80, F0 + 84); (lo, SPF)] x
    /\ outside [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win,
                 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win);
                (F0 + 96, F0 + 100); (lo, SPF)] x.
  Proof.
    intros L RNG st LB S SPF lo W1 F0 m1 x G W0 HA F64 ABK X KX.
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (LKB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.NoteKitA.lb_ablk LB) by (intros b Hb; apply LK; right; exact Hb).
    destruct KX as [O|BF].
    - unfold A_serWrapA.ser_kwinA in O. apply A_serWrapA.outside_appLA in O as [O1 O]. apply A_serWrapA.outside_appLA in O as [O2 O].
      apply A_serWrapA.outside_appLA in O as [O3 _].
      unfold kownW in O1. unfold A_vnvA.vnv_entW in O3. cbn [outside] in O1, O2, O3 |- *.
      destruct O1 as (_ & O1F & _). destruct O2 as (O2 & _). destruct O3 as (O3 & _).
      repeat split; try exact I; lia.
    - pose proof (A_serWrapA.ser_lbxA AI L RNG st LB F0 m1 x HA LKB F64 ABK BF) as (XA & XF & _).
      assert (XL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= x).
      { destruct BF as [(b & Hb & B1 & B2)|(a' & (cls & FA & fn & Hb & B1 & B2) & ->)].
        - pose proof (LKB b Hb) as AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
          lia.
        - pose proof (LKB _ Hb) as AB.
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in AB.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in AB.
          rewrite A_minvA.shadow_of_div. unfold SHB. clear - AB B1 B2. Z.div_mod_to_equations. lia. }
      cbn [outside]. repeat split; try exact I; lia.
  Qed.

  (** strm->msg of a deflate stream at ENT's memory: the kit's kstrA (A_serKstrA) at ma mod 2 ^ 64, and the head's
      message option *)
  Lemma kd_kstr_defA : forall (glob_shzA : mem -> Prop) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LBm : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (S SP0 lo W1 F0 : Z) (m m1 : mem) (msg ma : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ErrMsgsA.errmsgs_lawA glob_shzA -> glob_shzA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.zmsg_defA msg ma ->
    A_serCallA.ser_geoA L RNG (A_serWrapA.fkb1A F0 :: LB) S (SP0 - 128) lo W1 -> 8544 <= W1 -> SP0 <= 2^47 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    munch (A_vnvA.vnv_entW L lo SP0) m m1 -> wmono psegs m m1 ->
    A_serCallA.ser_memA AI L RNG st (A_serWrapA.fkb1A F0 :: LB) S (SP0 - 128) lo W1 m1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> AHEAPa L RNG st LBm m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    exists (str slack : list byte),
      kstrA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) (SP0 - 128) lo m1 (ma mod 2 ^ 64) str slack
      /\ (if ma mod 2 ^ 64 =? 0 then None else Some (map bv_unsigned str))
         = (if msg =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL then None
            else Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg msg)).
  Proof.
    intros glob_shzA L RNG st LB LBm S SP0 lo W1 F0 m m1 msg ma MSGS GS MI ZM G WB SPH0 ABK MUE WM CM RT HPm RIMG RISH.
    pose proof G as G'. destruct G' as (S8 & SH & S47 & SPS & SP32 & LOI & LOA & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & _).
    pose proof CM as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & H1 & SZ1 & SZS1).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct ZM as [(EM & ->)|(err & -> & R & C0)].
    { exists [], []. change (0 mod 2 ^ 64) with 0. split; [apply A_serKstrA.kstr_nullA|]. subst msg. reflexivity. }
    set (p := ma mod 2 ^ 64).
    assert (P64 : 0 <= p < 2 ^ 64) by (unfold p; apply Z.mod_pos_bound; lia).
    assert (C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (fun _ => None)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_z_errmsg + 8 * (2 - err)) 8 p).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in C0 |- *. unfold p.
      rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.Z_to_le_bytes_mod by (change (8 * Z.of_nat 8) with 64; lia). exact C0. }
    clearbody p. clear C0.
    pose proof (kerr_lowA err p R C P64) as (LO1 & HI1).
    set (strz := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZApiMisc.zmsg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR err)) in *.
    destruct (A_errmsgbA.errmsgb_A m1 err p MI1 R C P64) as (P0 & _).
    destruct (MSGS m MI GS err p R C P64) as (SHZ0 & AW0).
    assert (SHZ1 : shz psegs m1 p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1)).
    { eapply (A_serKeptA.ser_inblk_shzA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) S lo SP0 p _ m m1 SH LOI LOA ltac:(lia) SPH0 FKR);
        [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia| | exact SHZ0| | intros b Hb; right; exact Hb| exact H1].
      - left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
      - intros x O. apply MUE. apply A_serWrapA.outside_appLA in O as [O _]. exact O. }
    assert (AW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m1 p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1))
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.asan_win_wmono m m1 p _ AW0 WM).
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m1 HPm H1 RT).
    assert (MSB : forall m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m' ->
                  shz psegs m' p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m' p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1) ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_notemsgS.msg_strA m' p strz).
    { intros m' MI' SH' AW'. exact (proj2 (A_errmsgbA.errmsgb_A m' err p MI' R C P64) SH' AW'). }
    pose proof (MSB m1 MI1 SHZ1 AW1) as (sl1 & _ & _ & _ & RG & _).
    assert (NS : 0 <= Z.of_nat (nshz p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1))) by lia.
    assert (OUT : forall x, p <= x < p + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1 ->
                    outside (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) x).
    { intros x Hx. apply (A_serInfTopA.ki_img_outWA L RNG _ S (SP0 - 128) lo W1 F0 x G ltac:(lia) ABK). left.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *. lia. }
    assert (DSH : disjoint_from (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) (shadow_of p)
                    (Z.of_nat (nshz p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength strz + 1)))).
    { apply (A_serInfTopA.ki_shadow_disjA L RNG _ S (SP0 - 128) lo W1 F0 _ _ G ltac:(lia) ABK); [| | exact NS].
      + rewrite A_minvA.shadow_of_div. clear - P0. Z.div_mod_to_equations. lia.
      + rewrite A_minvA.nshz_val by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength; lia).
        rewrite !A_minvA.shadow_of_div. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength in *.
        clear - HI1 P0. Z.div_mod_to_equations. lia. }
    assert (LS4 : lo <= SP0 - 128 - 32 - 4096) by lia.
    assert (HM4 : HIGHMEM_LO <= SP0 - 128 - 32 - 4096) by (unfold HIGHMEM_LO; lia).
    assert (SP4 : SP0 - 128 - 32 <= 2 ^ 47) by lia.
    assert (RS4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (SP0 - 128 - 32 - 4096) 4096)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]).
    destruct (A_serKstrA.kstr_romA AI L RNG st LB (A_serWrapA.fkb1A F0 :: LB) (A_serWrapA.ser_kwinA L lo S (SP0 - 128) F0) (SP0 - 128) lo m1 p strz
                MSB P0 MI1 SHZ1 AW1 RT1 H1 OUT DSH LOI LS4 HM4 SP4 RIMG RISH RS4) as (slack & KS).
    exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes strz), slack. split; [exact KS|].
    assert (N0 : (p =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (N1 : (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR err =? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL) = false).
    { apply Z.eqb_neq. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_ERR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_NULL.
      destruct ((err <? -6) || (2 <? err)); lia. }
    rewrite N0, N1. f_equal. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes.
    exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_msgbA.map_bv8A strz RG).
  Qed.
End SerDefTopA.
