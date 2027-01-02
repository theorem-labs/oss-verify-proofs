(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2ModelA.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2ModelA.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): none (the tools' output as is).
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 7 border Require(s) re-pointed at the twin's D17b/ texts, 34 line(s) changed; nothing else differs *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                     (md5         ) with the patch list                             (0 patches). A MECHANICAL twin: no patch; only the Require rules and the whole-image constants. Every statement is the template's, word for word. *)
(* unit-d            (ZC on ASan, W5): uncompress2's model splits at implMDA over any allocator, the twins of
   DU/Zc/ZcU2TopModelU's Splits (u2_init_split at inflateInit2_m's return, u2_rest_split at inflateEnd_m's) and of
   DU/Zc/ZcU2DtRunU.zliftD_u2_dt (the init stream's data_type, by U2_DT), over ZcLiftA's zliftD_seqA / zliftD_retA and
   ZcU2LiftA.zliftD_post_runA. The model terms are U's own (machine-free). NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate Uncompr GzHeader InflateHead
  HarnessFacts InflateCarDef InflateInvCall.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcLiftA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcU2LiftA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LogU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2TopModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtRunU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2StepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
Module ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.

Section ModelA.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA unit.

  (** two models that agree at the hooks give the same zliftD *)
  Lemma zliftD_extG : forall {A} req garb (m m' : zhooks zghost -> SM zghost A) (d : DS) RNG s Q ms,
    (forall g, m (hooksD req garb) g = m' (hooksD req garb) g) ->
    implMDA RNG (zliftD dmalloc dfree req garb m' d) s Q ms ->
    implMDA RNG (zliftD dmalloc dfree req garb m d) s Q ms.
  Proof.
    intros A req garb m m' d RNG s Q ms E H. unfold ZHooksD.zliftD in *.
    rewrite ZS.bindD_getD_A in *. cbv beta in *. rewrite E. exact H.
  Qed.

  (** uncompress2_hm at inflateInit2_m's return (U's ZcU2TopModelU.u2_init_split) *)
  Theorem u2_init_splitA : forall dl source n (d : DS) RNG s Q1 Q ms,
    implMDA RNG (zliftD dmalloc dfree req_zc G0
                   (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) s Q1 ms ->
    (forall a1 g1 d1 s1 RNG1 ms1,
       inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS
         (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a1, g1) ->
       Q1 (a1, d1) s1 RNG1 ms1 -> d_alloc_n d1 = zg_tick g1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
       implMDA RNG1 (zliftD dmalloc dfree req_zc G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n a1) d1) s1 Q ms1) ->
    implMDA RNG (zliftD dmalloc dfree req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dl source n) d) s Q ms.
  Proof.
    intros dl source n d RNG s Q1 Q ms H1 K.
    set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.inflateInit2_gh t sc cf 0 [] (mkZCall [] 0 zstrm0)) as E1.
    set (a1 := match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gr t sc cf 0 with
               | Some (b, g) => let '(s0, z) := iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))) in
                                (Some s0, zret0 z Z_OK)
               | None => (None, zret0 (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))) Z_MEM_ERROR)
               end) in E1.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2_unif dl source n a1 t sc cf 1) as (a2 & i2 & D2 & E2L).
    assert (EM : uncompress2_hm ivar_16 (hooksD req_zc G0) dl source n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 0 [])
                 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n a1 (hooksD req_zc G0)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 1 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ev t sc cf 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.RSI])).
    { unfold uncompress2_hm. cbv zeta. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
    assert (E : uncompress2_hm ivar_16 (hooksD req_zc G0) dl source n (mkG t sc cf [])
                = Prog.MRet (a2, mkG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.tk t i2) sc cf (D2 ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ev t sc cf 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.RSI]))).
    { change (mkG t sc cf []) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 0 []). rewrite EM. exact (E2L _). }
    assert (E2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n a1 (hooksD req_zc G0)
                   (mkG (zg_tick (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 1 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ev t sc cf 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.RSI])) sc cf [])
                 = Prog.MRet (a2, mkG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.tk t i2) sc cf D2)).
    { pose proof (E2L []) as X. rewrite app_nil_r in X. exact X. }
    pose proof (ZcU2LiftA.zliftD_post_runA dmalloc dfree req_zc G0 _ d a1
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 1 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ev t sc cf 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.RSI]) RNG s Q1 ms E1 H1) as H1'.
    apply (ZcLiftA.zliftD_seqA dmalloc dfree req_zc G0
             (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n) (fun hk => uncompress2_hm ivar_16 hk dl source n) d
             a1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 1 [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.ev t sc cf 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.RSI]) a2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.tk t i2) D2
             RNG s _ Q ms E1 E E2 H1').
    intros d1 s1 RNG1 ms1 (HQ & _ & Et & Es & Ec). cbn [fst snd] in Et, Es, Ec.
    exact (K a1 _ d1 s1 RNG1 ms1 E1 HQ Et Es Ec).
  Qed.

  (** REST_hm at inflateEnd_m's return: the final return of [u2_res] (U's ZcU2TopModelU.u2_rest_split) *)
  Theorem u2_rest_splitA : forall dl n x (d : DS) RNG s Q1 Q ms,
    implMDA RNG (zliftD dmalloc dfree req_zc G0 (fun hk => inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) d) s Q1 ms ->
    (forall r d1 s1 RNG1 ms1, Q1 (r, d1) s1 RNG1 ms1 ->
       evtF psegs RNG1 (Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dl n x, d1) s1 RNG1) ms1) ->
    implMDA RNG (zliftD dmalloc dfree req_zc G0 (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.REST_hm dl n hk x) d) s Q ms.
  Proof.
    intros dl n x d RNG s Q1 Q ms H1 K.
    apply (zliftD_extG req_zc G0 _
             (fun hk => sbind (inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ => sret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dl n x)))
             d RNG s Q ms (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.REST_eq dl n (hooksD req_zc G0) x)).
    set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2LogU.inflateEnd_unif t sc cf (u2_s x) (mkZCall [] 0 (u2_z x)) 0) as (r1 & i1 & D1 & E1L).
    pose proof (E1L []) as E1. rewrite app_nil_r in E1.
    assert (E : sbind (inflateEnd_m (hooksD req_zc G0) (u2_s x) (mkZCall [] 0 (u2_z x)))
                  (fun _ => sret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dl n x)) (mkG t sc cf [])
                = Prog.MRet (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dl n x, mkG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.tk t i1) sc cf ([] ++ D1))).
    { change (mkG t sc cf []) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf 0 []). rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1).
      reflexivity. }
    apply (ZcLiftA.zliftD_seqA dmalloc dfree req_zc G0 (fun hk => inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x)))
             (fun _ _ => sret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dl n x)) _ d r1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.gh t sc cf i1 D1)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_res dl n x) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogCompress.tk t i1) [] RNG s Q1 Q ms E1 E eq_refl H1).
    intros d1 s1 RNG1 ms1 HQ. apply ZcLiftA.zliftD_retA. exact (K r1 d1 s1 RNG1 ms1 HQ).
  Qed.

  (** the init stream's data_type (U's ZcU2DtRunU.zliftD_u2_dt) *)
  Lemma zliftD_u2_dtA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2DtRunU.U2_DT -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.CAR_INFLATE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.UI_INFLATE ->
    forall dl source n s r dt (d : DS) RNG st Q ms,
      (exists g0 g1, Inflate.inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS g0
                     = Prog.MRet ((Some s, r), g1)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZLogUncompress.JST (is_self_blk s) s -> InflateCarDef.CAR s -> InflateInvCall.UI s -> is_window_blk s = None ->
      zr_rc r = Z_OK -> zs_total_out (zr_strm r) = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2StepU.zrng (zr_strm r) -> -2^31 <= dt < 2^31 ->
      Forall (fun b => 0 <= b < 256) source -> zlength source + 4 < 2^31 -> n = zlength source -> 0 <= dl < 2^31 ->
      implMDA RNG (zliftD dmalloc dfree req_zc G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt)) d)
        st Q ms ->
      implMDA RNG (zliftD dmalloc dfree req_zc G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n (Some s, r)) d) st Q ms.
  Proof.
    intros U CI UI dl source n s r dt d RNG st Q ms E JS CS US WN RC TO ZR DT B1 B2 EN DL H.
    apply (zliftD_extG req_zc G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n (Some s, r))
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc.ZcU2TopModelU.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt)) d RNG st Q ms); [| exact H].
    intros g. symmetry. exact (U CI UI dl source n s r dt g E JS CS US WN RC TO ZR DT B1 B2 EN DL).
  Qed.
End ModelA.
