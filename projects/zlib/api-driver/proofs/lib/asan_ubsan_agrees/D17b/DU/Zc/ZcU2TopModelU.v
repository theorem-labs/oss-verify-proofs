(** * DU/Zc/ZcU2TopModelU: uncompress2's model, split for its top (unit-d, ZC_U). Machine-free.

    uncompress2_stmtU's model is ONE zliftD of [uncompress2_hm]. The top runs it at the empty block table and carries it
    back ([u2_hm_frees] gives ZcLift.zliftD_tbl's two premises). Then it splits it in two places:
    - [u2_init_split]: at inflateInit2_m's return. What follows is [u2_hm2]: on success the loop
      (ZcU2LiftU.u2_m with [REST_hm], the part after the loop), else the early return.
    - [u2_rest_split]: REST_hm at inflateEnd_m's return. What follows is the final [sret] of [u2_res].
    [RU_hm] is REST_hm's uniform runs (u2_iter's [RU]). Every run is uniform (ZcU2LogU), so zliftD_seq's three run
    equations come from one run each. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Exec ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogUncompress.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcLift. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LogU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcC2MainU.   (* frees_ok_lifo: qualified *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** ** The model's parts, as uncompress2_hm spells them (InflateHead) *)
(** what follows the loop, for destLen [dl] and sourceLen [n] *)
(* zlib 1.4 (model move M3,                  ): REST_hm / u2_res / u2_hm2 follow InflateHead.uncompress2_hm's 1.4
   body: no       byte (the loop starts with left = dl, the output is the loop's whatever dl is), *destLen =
   dl - (left + avail_out), *sourceLen = n - (len + avail_in), Z_BUF_ERROR becomes Z_DATA_ERROR iff len + avail_in
   = 0; an inflateInit failure returns dl untouched. *)
Definition REST_hm (dl n : Z) (hk : zhooks zghost) (x : u2st) : SM zghost (Z * list Z * Z * Z) :=
  let len' := wrap64 (u2_len x + u2_avail_in x) in
  let left' := wrap64 (u2_left x + u2_avail_out x) in
  let sourceLen_out := wrap64 (n - len') in
  let destLen_out := wrap64 (dl - left') in
  sbind (inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ =>
  let err := u2_err x in
  let rc := if err =? Z_STREAM_END then Z_OK
            else if err =? Z_NEED_DICT then Z_DATA_ERROR
            else if (err =? Z_BUF_ERROR) && (len' =? 0) then Z_DATA_ERROR
            else err in
  sret (rc, List.rev_append (u2_out_rev x) [], destLen_out, sourceLen_out)).

(** uncompress2's result from the loop's final state: (rc, the output, *destLen, *sourceLen) *)
Definition u2_res (dl n : Z) (x : u2st) : Z * list Z * Z * Z :=
  let len' := wrap64 (u2_len x + u2_avail_in x) in
  let left' := wrap64 (u2_left x + u2_avail_out x) in
  let sourceLen_out := wrap64 (n - len') in
  let destLen_out := wrap64 (dl - left') in
  let err := u2_err x in
  let rc := if err =? Z_STREAM_END then Z_OK
            else if err =? Z_NEED_DICT then Z_DATA_ERROR
            else if (err =? Z_BUF_ERROR) && (len' =? 0) then Z_DATA_ERROR
            else err in
  (rc, List.rev_append (u2_out_rev x) [], destLen_out, sourceLen_out).

(** after inflateInit2_m's return [a1]: the loop and REST_hm, or the early return *)
Definition u2_hm2 (dl : Z) (source : list Z) (n : Z) (a1 : option inflate_state * ZRet) :
    zhooks zghost -> SM zghost (Z * list Z * Z * Z) :=
  fun hk =>
    let '(os, r) := a1 in
    match os with
    | None => sret (zr_rc r, [], dl, n)
    | Some s => ZcU2LiftU.u2_m _ (REST_hm dl n) source (dl + n + 4)
                  (mkU2 s (zr_strm r) n dl 0 0 0 [] Z_OK) hk
    end.

(** REST_hm is inflateEnd_m, then the final return *)
Lemma REST_eq : forall dl n hk x g,
  REST_hm dl n hk x g = sbind (inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ => sret (u2_res dl n x)) g.
Proof.
  intros dl n hk x g. unfold REST_hm, u2_res. cbv zeta. reflexivity.
Qed.

(** a uniform run, through a pointwise-equal model *)
Lemma unif_ext : forall t sc cf {A} (m m' : SM zghost A) i, (forall g, m g = m' g) ->
  ZcU2LogU.unif t sc cf m' i -> ZcU2LogU.unif t sc cf m i.
Proof. intros t sc cf A m m' i E (a & i' & D & H). exists a, i', D. intros L. rewrite E. exact (H L). Qed.

(** REST_hm's runs are uniform (ZcU2LiftU.u2_iter's [RU]) *)
Lemma RU_hm : forall dl n t sc cf x i, ZcU2LogU.unif t sc cf (REST_hm dl n (hooksD req_zc G0) x) i.
Proof.
  intros dl n t sc cf x i. apply (unif_ext t sc cf _ _ i (REST_eq dl n (hooksD req_zc G0) x)).
  apply ZcU2LogU.unif_sbind; [apply ZcU2LogU.inflateEnd_unif| intros a j; apply ZcU2LogU.unif_sret].
Qed.

(** u2_hm2's runs are uniform *)
Lemma u2_hm2_unif : forall dl source n a1 t sc cf i, ZcU2LogU.unif t sc cf (u2_hm2 dl source n a1 (hooksD req_zc G0)) i.
Proof.
  intros dl source n [[s|] r] t sc cf i; unfold u2_hm2; [| apply ZcU2LogU.unif_sret].
  unfold ZcU2LiftU.u2_m. apply ZcU2LogU.unif_sbind; [| intros x j; apply RU_hm].
  apply (ZcU2LogU.hloop_unif t sc cf (Z.to_nat (dl + n + 4))). reflexivity.
Qed.

(** inflateInit2_m's successful run: the state is JST at its own block with no window, one tick on (ZcU2StepU.u2_init's
    premises, with b0 := is_self_blk s) *)
Lemma u2_init_run : forall t sc cf s r g1,
  inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG t sc cf []) = Prog.MRet ((Some s, r), g1) ->
  ZLogUncompress.JST (is_self_blk s) s /\ is_window_blk s = None /\ zg_tick g1 = ZLiftFacts.ticks 1 t /\ zr_rc r = Z_OK.
Proof.
  intros t sc cf s r g1 E.
  change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []) in E. rewrite ZLogUncompress.inflateInit2_gh in E.
  destruct (ZLogCompress.gr t sc cf 0) as [[b g]|]; [| discriminate E].
  destruct (iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
  injection E as -> <- <-. pose proof (ZLogUncompress.iinit_JST g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [J W].
  rewrite EI in J, W. cbn [fst] in J, W. pose proof J as (JB & _). rewrite JB.
  split; [exact J|]. split; [exact W|]. split; reflexivity.
Qed.

(** ** zliftD_tbl's premises: the whole run, and its frees hit only its own allocations *)
Lemma u2_hm_frees : forall dl inb n t sc cf, exists a g,
  uncompress2_hm ivar_16 (hooksD req_zc G0) dl inb n (mkG t sc cf []) = Prog.MRet (a, g)
  /\ ZcLift.frees_ok (rev (zg_log g)) [].
Proof.
  intros dl inb n t sc cf.
  destruct (ZLogUncompress.uncompress2_run t sc cf dl inb n) as (a & g & E & _ & _ & _ & es & HA & _ & _ & HL).
  exists a, g. split; [exact E|]. rewrite HL.
  replace (es ++ ZLogCompress.frees_of es) with (es ++ ZLogCompress.frees_of es ++ []) by (rewrite app_nil_r; reflexivity).
  apply (proj2 (ZcC2MainU.frees_ok_lifo es [] [] HA)). exact I.
Qed.

(** ** The splits *)
Section Splits.
  Context {St ptr TT HH : Type} (segs : list Segment).
  #[local] Abbreviation DSX := (dstate ptr TT HH).
  Variable dmalloc : Z -> Monad.M St (option ptr).
  Variable dfree : ptr -> Monad.M St unit.

  (** the zliftD of a return *)
  Lemma zliftD_ret_g : forall {A} req garb (a : A) (d : DSX) s Q ms,
    evt segs (Q (a, d) s) ms -> implM segs (zliftD dmalloc dfree req garb (fun _ => sret a) d) s Q ms.
  Proof.
    intros A req garb a d s Q ms H.
    apply (proj2 (ZcLift.zliftD_unfold segs dmalloc dfree req garb (fun _ => sret a) d a
                    (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) s Q ms eq_refl)).
    change (implM segs (retD a (sd_alloc_n d (d_alloc_n d))) s Q ms).
    replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity).
    apply implM_ret. exact H.
  Qed.

  (** uncompress2_hm at inflateInit2_m's return *)
  Theorem u2_init_split : forall dl source n (d : DSX) s Q1 Q ms,
    implM segs (zliftD dmalloc dfree req_zc G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) s Q1 ms ->
    (forall a1 g1 d1 s1 ms1,
       inflateInit2_m ivar_16 (hooksD req_zc G0) (mkZCall [] 0 zstrm0) DEF_WBITS (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
         = Prog.MRet (a1, g1) ->
       Q1 (a1, d1) s1 ms1 -> d_alloc_n d1 = zg_tick g1 -> d_sched32 d1 = d_sched32 d -> d_cfg d1 = d_cfg d ->
       implM segs (zliftD dmalloc dfree req_zc G0 (u2_hm2 dl source n a1) d1) s1 Q ms1) ->
    implM segs (zliftD dmalloc dfree req_zc G0 (fun hk => uncompress2_hm ivar_16 hk dl source n) d) s Q ms.
  Proof.
    intros dl source n d s Q1 Q ms H1 K.
    set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
    pose proof (ZLogUncompress.inflateInit2_gh t sc cf 0 [] (mkZCall [] 0 zstrm0)) as E1.
    set (a1 := match ZLogCompress.gr t sc cf 0 with
               | Some (b, g) => let '(s0, z) := iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))) in
                                (Some s0, zret0 z Z_OK)
               | None => (None, zret0 (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0))) Z_MEM_ERROR)
               end) in E1.
    destruct (u2_hm2_unif dl source n a1 t sc cf 1) as (a2 & i2 & D2 & E2L).
    assert (EM : uncompress2_hm ivar_16 (hooksD req_zc G0) dl source n (ZLogCompress.gh t sc cf 0 [])
                 = u2_hm2 dl source n a1 (hooksD req_zc G0) (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI])).
    { unfold uncompress2_hm. cbv zeta. rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
    assert (E : uncompress2_hm ivar_16 (hooksD req_zc G0) dl source n (mkG t sc cf [])
                = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf (D2 ++ [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI]))).
    { change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []). rewrite EM. exact (E2L _). }
    assert (E2 : u2_hm2 dl source n a1 (hooksD req_zc G0)
                   (mkG (zg_tick (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI])) sc cf [])
                 = Prog.MRet (a2, mkG (ZLogCompress.tk t i2) sc cf D2)).
    { pose proof (E2L []) as X. rewrite app_nil_r in X. exact X. }
    pose proof (ZcU2LiftU.zliftD_post_run segs dmalloc dfree req_zc G0 _ d a1
                  (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI]) s Q1 ms E1 H1) as H1'.
    apply (ZcLift.zliftD_seq segs dmalloc dfree req_zc G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS)
             (u2_hm2 dl source n) (fun hk => uncompress2_hm ivar_16 hk dl source n) d
             a1 (ZLogCompress.gh t sc cf 1 [ZLogCompress.ev t sc cf 0 ZLogUncompress.RSI]) a2 (ZLogCompress.tk t i2) D2
             s _ Q ms E1 E E2 H1').
    intros d1 s1 ms1 (HQ & _ & Et & Es & Ec). cbn [fst snd] in Et, Es, Ec.
    exact (K a1 _ d1 s1 ms1 E1 HQ Et Es Ec).
  Qed.

  (** REST_hm at inflateEnd_m's return: the final return of [u2_res] *)
  Theorem u2_rest_split : forall dl n x (d : DSX) s Q1 Q ms,
    implM segs (zliftD dmalloc dfree req_zc G0 (fun hk => inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) d) s Q1 ms ->
    (forall r d1 s1 ms1, Q1 (r, d1) s1 ms1 -> evt segs (Q (u2_res dl n x, d1) s1) ms1) ->
    implM segs (zliftD dmalloc dfree req_zc G0 (fun hk => REST_hm dl n hk x) d) s Q ms.
  Proof.
    intros dl n x d s Q1 Q ms H1 K.
    apply (ZcU2LiftU.zliftD_ext segs dmalloc dfree req_zc G0 _
             (fun hk => sbind (inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ => sret (u2_res dl n x))) d s Q ms
             (REST_eq dl n (hooksD req_zc G0) x)).
    set (t := d_alloc_n d) in *. set (sc := d_sched32 d) in *. set (cf := d_cfg d) in *.
    destruct (ZcU2LogU.inflateEnd_unif t sc cf (u2_s x) (mkZCall [] 0 (u2_z x)) 0) as (r1 & i1 & D1 & E1L).
    pose proof (E1L []) as E1. rewrite app_nil_r in E1.
    assert (E : sbind (inflateEnd_m (hooksD req_zc G0) (u2_s x) (mkZCall [] 0 (u2_z x))) (fun _ => sret (u2_res dl n x))
                  (mkG t sc cf []) = Prog.MRet (u2_res dl n x, mkG (ZLogCompress.tk t i1) sc cf ([] ++ D1))).
    { change (mkG t sc cf []) with (ZLogCompress.gh t sc cf 0 []). rewrite (ZLogFacts.sbind_run _ _ _ _ _ E1). reflexivity. }
    apply (ZcLift.zliftD_seq segs dmalloc dfree req_zc G0 (fun hk => inflateEnd_m hk (u2_s x) (mkZCall [] 0 (u2_z x)))
             (fun _ _ => sret (u2_res dl n x)) _ d r1 (ZLogCompress.gh t sc cf i1 D1) (u2_res dl n x) (ZLogCompress.tk t i1) []
             s Q1 Q ms E1 E eq_refl H1).
    intros d1 s1 ms1 HQ. apply zliftD_ret_g. exact (K r1 d1 s1 ms1 HQ).
  Qed.
End Splits.
