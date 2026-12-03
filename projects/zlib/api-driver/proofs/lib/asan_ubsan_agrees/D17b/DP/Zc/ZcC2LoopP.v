(*                      (         's G10 speed helper,     ,     (3)): SPEED-ONLY SUPERSEDES of          's          
   Statements unchanged; two proof sentences only: srep_zc_nohdr's EG takes the gzhead field of dcoreq by one projection
   (f_equal of a match) instead of a 45-way injection;                    's extent-cell bound states the cell size by
   change (4096) instead of cbn, which unfolded the schedule inside the cell. *)
(* zlib 1.4 (      ,           ;              's ZcC2LoopU by                     ): the loop is compress2_z's now
   (compress2 and compress are 32-byte wrappers over it). Its control flow is the 1.3.1 loop's at compress2_z + 0x9c ..
   + 0x10c, with other saved registers: s0 = destLen's cell, s1 = dest (1.3.1: sourceLen), s2 = sourceLen (1.3.1: the
   cap), s3 = left (1.3.1: source), s4 = the cap 2^32 - 1 (1.3.1: left). The two return pcs are fa_zalloc_hook+0x10 and fa_zalloc_hook+0x58.
   The comments below still give the 1.3.1 offsets. *)
(* mmap-port            (ZC_P,                      ): the PLAIN twin of unit-d's ZcC2LoopU.v (md5         ), made by
                    the DU modules -> their DP twins, AddrU -> AddrP, compress2's offsets - 0xc from + 0x40 on
   (the plain body has no destLen traps). U header follows. *)
(** *                  compress2's deflate loop on the plain image (unit-d's ZC_U text, P twin by mmap-port). The machine loop

      do { if (avail_out == 0) refill out; if (avail_in == 0) refill in; err = deflate(&stream, len ? 0 : 4); }
      while (err == Z_OK);

    (compress2+0xa4 .. +0xf4 on the UBSan image, the stream at compress2's sp) against the model's [compress2_loop]:
    one pass per [compress2_body], from the deflate contract over the zc stream ([ZdStmt2DP.deflate_stmtP] at
    [srep_def_h HK_ZC] and the trivial trep,             's        /        rulings), the passes bounded by the measure
    [c2M] under [C2_PROG] (each Z_OK pass consumes or produces: a Section hypothesis, discharged by the model's
    progress lemma).
    This part: what a deflate call keeps (the client addresses outside the output, by the call's munch), and one pass's
    deflate call ([c2_call]). *)
(*                      (      G10, r2): decimal addresses: 4 literal(s) of r2a held an 11-15 code or data address in DECIMAL, which       's rs2 relabel
   (hex only) left unchanged;                           wrote them by rs2's own map (11-15 twin -> r2 twin, same
   file, name and size; offset kept): 4 as symaddr ((SymR2P.s_<sym> + 0x<off>)%Z) (AddrP form first, SymR2P since rs5 added the symbols). *)
(*           decmap: added for the decimal-address relabel *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import SymAddrR2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SymR2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcRep0P.   (* srep_def_zc0P, DEF's stream (C1p rider) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.   (* hook_kind, HK_ZC, gzh_addr: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.   (* srep_def_h: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeq.   (* dcoreq: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zc Require ZcStmtDP.   (* zcX: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcModel.   (* deflate_gm_null: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Malloc_ifaceP.   (* rw_cells_app: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepLawsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdLawsHkP.   (* zs_cur, cur_ivl, curf_hk: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZLogCompress ZArmsFacts12.   (* CI, c2_body_CI, bytesZ: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateInv DeflInvCore RefDeflateRel RefDeflatePost.   (* DI, dcore_entry: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.   (* dslp_window_bad: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcProgU.   (* core_prog: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqCore.   (* HWL: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcHwlU.   (* HWL_pres_deflate_m: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflInitLib.   (* E7.0f: HDRP, sLM: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr! *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.   (* br_t / br_f *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZdStmtDP ZdStmt2DP.   (*      ZdStmtDP ZdStmt2DP -> Tr2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** [outside] from a pointwise fact on every window *)
Lemma outside_of_forall : forall W x, Forall (fun iv : Z * Z => ~ (fst iv <= x < snd iv)) W -> outside W x.
Proof.
  induction W as [|[l h] W IH]; intros x H; cbn [outside]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH x H2)].
Qed.

Lemma Forall_blk_ivls : forall (P : Z * Z -> Prop) (L : N -> option block) (ids : list N),
  (forall b blk, In b ids -> L b = Some blk -> P (blk_addr blk, blk_addr blk + blk_size blk)) -> Forall P (blk_ivls L ids).
Proof.
  intros P L ids H. unfold blk_ivls. apply Forall_forall. intros iv Hiv.
  apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
  destruct (L b) as [blk|] eqn:E; [| destruct Hiv].
  destruct Hiv as [<-|[]]. exact (H b blk Hb E).
Qed.

Lemma nodup_map_eq : forall {A B} (f : A -> B) (l : list A) x y,
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND Hx Hy E; [destruct Hx|].
  cbn in ND. inversion ND as [|? ? NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy]; try reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH x y ND' Hx Hy E).
Qed.

Section Keep.
  Context {rc : runConstT}.

  (** ** What a deflate call on a stream at [SP] (below the caller's [sp0]) keeps: every client address of the caller's
      block list [LB] outside [X] (which covers the output). The stream's blocks are heap blocks of the full list
      [LBx] that are not the caller's. *)
  Lemma rpres_of_strm_munch : forall (st : PState) (LB LBx : list block) (L : N -> option block) (ids : list N) (m m' : mem)
      (lo SP sp0 outp cap : Z) (X : Z -> Prop),
    RHEAP st LBx m -> (forall blk, In blk LB -> In blk LBx) ->
    (forall b blk, In b ids -> L b = Some blk -> In blk LBx /\ ~ In blk LB) ->
    SP + 112 <= sp0 -> ATOP <= lo -> lo <= SP ->
    (forall a, outp <= a < outp + cap -> X a) ->
    munch ((SP, SP + ZSTRM_SIZE) :: blk_ivls L ids ++ [(outp, outp + cap)] ++ [(lo, SP)]) m m' -> wmono psegs m m' ->
    rpres LB sp0 X m m'.
  Proof.
    intros st LB LBx L ids m m' lo SP sp0 outp cap X HP SUB BLK SPS ATL LOSP OX MU WM.
    pose proof (@ATOP_lo rc) as AL.
    assert (IMG : AddrP.img_hi < ATOP) by lia.
    intros a Ha HC HX. split; [| intros W0; apply WM; exact W0].
    apply MU. rewrite wa_unsigned by lia. apply outside_of_forall.
    assert (WHERE : sp0 <= a \/ (AddrP.seg2_lo <= a < AddrP.img_hi)
                    \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b)).
    { destruct HC as [H1|[[H1 _]|(b & Hb & Hr)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| exact Hr]]. }
    (* every block of LB lies below ATOP *)
    assert (LBlo : forall b, In b LB -> blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (SUB b Hb)) as (_ & _ & _ & R & _). exact R. }
    constructor; [| apply Forall_app; split; [| apply Forall_app; split]].
    - (* the stream struct, in the caller's frame below sp0 and above lo *)
      cbn [fst snd]. unfold ZSTRM_SIZE. intros Hin.
      destruct WHERE as [W1|[W1|(b & Hb & Hr)]]; [lia| lia| pose proof (LBlo b Hb); lia].
    - (* the stream's blocks: heap blocks that are not the caller's *)
      apply Forall_blk_ivls. intros b blk Hb Hblk. cbn [fst snd]. intros Hin.
      destruct (BLK b blk Hb Hblk) as [INX NIN].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP INX) as (_ & _ & _ & R1 & R2).
      destruct WHERE as [W1|[W1|(b' & Hb' & Hr)]]; [lia| lia|].
      assert (NE : blk_id b' <> blk_id blk).
      { intros E. apply NIN. rewrite <- (nodup_map_eq blk_id LBx b' blk (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (SUB b' Hb') INX E).
        exact Hb'. }
      pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (SUB b' Hb') INX NE). lia.
    - (* the output, inside X *)
      constructor; [| constructor]. cbn [fst snd]. intros Hin. exact (HX (OX a Hin)).
    - (* the free stack [lo, SP) *)
      constructor; [| constructor]. cbn [fst snd]. intros Hin.
      destruct WHERE as [W1|[W1|(b & Hb & Hr)]]; [lia| lia| pose proof (LBlo b Hb); lia].
  Qed.
End Keep.

(** ** The model's pass, spelled out: the refills, the call, the update *)
Definition c2_out (x : c2st) : list Z := List.rev_append (c2_out_rev x) [].
Definition c2_ao (x : c2st) : Z :=
  if c2_avail_out x =? 0 then (if C2_MAX <? c2_left x then C2_MAX else c2_left x) else c2_avail_out x.
Definition c2_lf (x : c2st) : Z := if c2_avail_out x =? 0 then c2_left x - c2_ao x else c2_left x.
Definition c2_ai (x : c2st) : Z :=
  if c2_avail_in x =? 0 then (if C2_MAX <? c2_sourceLen x then C2_MAX else c2_sourceLen x) else c2_avail_in x.
Definition c2_sl (x : c2st) : Z := if c2_avail_in x =? 0 then c2_sourceLen x - c2_ai x else c2_sourceLen x.
Definition c2_fl (x : c2st) : Z := if negb (c2_sl x =? 0) then Z_NO_FLUSH else Z_FINISH.
Definition c2_zc (source : list Z) (x : c2st) : ZCall :=
  mkZCall (zfirstn (c2_ai x) (zskipn (c2_in_pos x) source)) (c2_ao x) (c2_z x).

Lemma c2_body_eq : forall source x,
  compress2_body source x =
    let '(s, r) := deflate_m (c2_s x) (c2_zc source x) (c2_fl x) in
    mkC2 s (zr_strm r) (c2_lf x) (c2_sl x) (c2_in_pos x + zr_consumed r) (c2_ai x - zr_consumed r)
         (c2_ao x - zlength (zr_output r)) (List.rev_append (zr_output r) (c2_out_rev x)) (zr_rc r).
Proof.
  intros source x. unfold compress2_body, c2_zc, c2_fl, c2_sl, c2_ai, c2_lf, c2_ao.
  destruct (c2_avail_out x =? 0); destruct (c2_avail_in x =? 0); reflexivity.
Qed.

(** the measure: input not yet consumed plus output room not yet used *)
Definition c2M (x : c2st) : Z := c2_avail_in x + c2_sourceLen x + c2_avail_out x + c2_left x.

(** the refills move bytes between the cursor and the rest, keeping the sums *)
Lemma c2_refill_sums : forall x, c2_ai x + c2_sl x = c2_avail_in x + c2_sourceLen x /\ c2_ao x + c2_lf x = c2_avail_out x + c2_left x.
Proof.
  intros x. unfold c2_sl, c2_lf. unfold c2_ai, c2_ao.
  destruct (Z.eqb_spec (c2_avail_in x) 0); destruct (Z.eqb_spec (c2_avail_out x) 0); cbv beta iota; split; lia.
Qed.

(** ** Progress (C2_PROG): under ZLogCompress's loop invariant, a Z_FINISH pass that returns Z_OK consumed input or
    produced output (ZcProgU.core_prog over the call's dcore entry state), so the measure drops *)
Lemma c2_body_prog : forall source B DL x, ZArmsFacts12.bytesZ source -> ZLogCompress.CI B DL x -> c2_sl x = 0 ->
  c2_err (compress2_body source x) = Z_OK -> c2M (compress2_body source x) < c2M x.
Proof.
  intros source B DL x Hsrc C SL0 EOK.
  destruct C as [Hdwf HDI Hlbs Had Hz Hleft Hao Hai Hsl Hpos Hout Hblks Hlen0 Htot Hrc0].
  pose proof (c2_refill_sums x) as (RS1 & RS2).
  assert (AO : 0 <= c2_ao x < 2^32).
  { unfold c2_ao, C2_MAX. destruct (Z.eqb_spec (c2_avail_out x) 0); [destruct (Z.ltb_spec 4294967295 (c2_left x)) |]; lia. }
  assert (AI : 0 <= c2_ai x < 2^32).
  { unfold c2_ai, C2_MAX. destruct (Z.eqb_spec (c2_avail_in x) 0); [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x)) |]; lia. }
  assert (FL : c2_fl x = Z_FINISH) by (unfold c2_fl; rewrite SL0; reflexivity).
  rewrite c2_body_eq in EOK |- *. rewrite FL in EOK |- *. unfold deflate_m in EOK |- *.
  set (zc := c2_zc source x) in *.
  assert (Hzc : RefDeflateRel.zcall_ok zc).
  { subst zc. unfold RefDeflateRel.zcall_ok, c2_zc. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|]. split; [exact AO|].
    split; [pose proof (ZLogCompress.zlength_zfirstn_le (c2_ai x) (zskipn (c2_in_pos x) source) ltac:(lia)); lia|].
    apply ZLogCompress.bytes_zfirstn_zskipn. exact Hsrc. }
  pose proof (DeflInvCore.dcore_entry (ds_w_size (c2_s x)) (ds_hash_size (c2_s x)) (ds_lit_bufsize (c2_s x) * 4)
                (zlength (zc_input zc)) (zc_avail_out zc) (zs_total_out (zc_strm zc)) (c2_s x) zc HDI Hzc Had
                eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl) as D.
  pose proof (ZcProgU.core_prog_sum _ _ _ _ _ _ Hlbs _ D) as PG.
  destruct (deflate_core (set_strm (c2_s x) (cstrm_of_call zc)) Z_FINISH) as [s1 rc] eqn:EC.
  cbn [fst snd] in PG. cbn beta iota in EOK |- *. cbn [c2_err zr_rc zret_of_cs] in EOK.
  assert (LO : zlength (cs_output (ds_strm s1)) = zlength (cs_out_rev (ds_strm s1))) by exact (RefDeflatePost.zlength_cs_output _).
  destruct (PG EOK) as (P1 & P2 & P3). unfold c2M. cbn [c2_avail_in c2_sourceLen c2_avail_out c2_left zr_consumed zr_output zret_of_cs].
  rewrite LO. clear -P1 P2 P3 RS1 RS2. unfold ZIface.zlength in P2, P3. unfold zlength. lia.
Qed.

(** ** The window the patch-14 guard tests (E7.0's deflate_stmtP premise): DeflateInv's di_bs0 / di_ma1 cover two of
    its three cases, [hw_ok] the third (high_water covers strstart + lookahead at levels 1-9;                             ),
    which the loop takes from DeflateDeqCore's [HWL] (ZcHwlU) *)
Definition hw_ok (s : deflate_state) : Prop := ds_level s <> 0 -> ds_strstart s + ds_lookahead s <= ds_high_water s.

Lemma hw_ok_of_HWL : forall s, DeflateDeqCore.HWL s -> hw_ok s.
Proof. intros s H. exact (ZcHwlU.HWL_hw s H). Qed.

Lemma window_good : forall s, DeflateInv.DI s -> hw_ok s -> ZArmsD.dslp_window_bad s = false.
Proof.
  intros s [_ I] HW. unfold ZArmsD.dslp_window_bad.
  assert (EZ : ds_level (DeflateInv.zin s) = ds_level s /\ ds_block_start (DeflateInv.zin s) = ds_block_start s
               /\ ds_match_available (DeflateInv.zin s) = ds_match_available s /\ ds_strstart (DeflateInv.zin s) = ds_strstart s)
    by (destruct s; repeat split).
  destruct EZ as (E1 & E2 & E3 & E4).
  pose proof (DeflateInv.di_bs0 _ _ _ _ I) as BS0. pose proof (DeflateInv.di_ma _ _ _ _ I) as MA.
  pose proof (DeflateInv.di_ma1 _ _ _ _ I) as MA1.
  rewrite E1, E2 in BS0. rewrite E3 in MA, MA1. rewrite E1, E4 in MA1.
  destruct (Z.eqb_spec (ds_level s) 0) as [L0|L0].
  - apply Z.ltb_ge. exact (BS0 L0).
  - apply Bool.orb_false_iff. split; [apply Z.ltb_ge; exact (HW L0)|].
    destruct MA as [M|M]; rewrite M.
    + replace (negb (0 =? 0)) with false by reflexivity. rewrite Bool.andb_false_r. reflexivity.
    + replace (ds_strstart s =? 0) with false by (symmetry; apply Z.eqb_neq; specialize (MA1 M L0); lia).
      rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** E7.0f: deflateInit2_'s state (DeflInitLib.sLM: status INIT, or GZIP with wrap 2) has its header progress against
    any record *)
Lemma hdrp_LM : forall gzh g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method,
  DeflateHdrpDef.HDRP gzh (DeflInitLib.sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method).
Proof.
  intros gzh g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method.
  pose proof (DeflInitLib.sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method)
    as (_ & _ & _ & _ & _ & _ & _ & _ & EW & ES & _).
  destruct (Z.eqb_spec wrp 2) as [W|W].
  - apply DeflateHdrpDef.HDRP_gzip; [| rewrite EW; exact W].
    rewrite ES. unfold DeflInitLib.rk_status'. destruct (Z.eqb_spec wrp 2); [reflexivity| contradiction].
  - apply DeflateHdrpDef.HDRP_init. rewrite ES. unfold DeflInitLib.rk_status'.
    destruct (Z.eqb_spec wrp 2); [contradiction| reflexivity].
Qed.

(** ** A zc stream represented with the empty header map has no gz header: gzhead 0 and a status outside the four
    header states (srep's twin agrees with the model state on both: DEQs' dcoreq; dsk_legal) *)
Lemma srep_zc_nohdr : forall (m : mem) (L : N -> option block) pv z ds gzh,
  ZdRepP.srep_def_h ZRepP.HK_ZC m L (fun _ => None) pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  ds_gzhead ds = 0 /\ ds_status ds <> EXTRA_STATE /\ ds_status ds <> NAME_STATE /\ ds_status ds <> COMMENT_STATE
  /\ ds_status ds <> HCRC_STATE.
Proof.
  (* r16 (            ): dsk_legal no longer excludes the header states (di_live dropped); HDRP does at gzhead 0 *)
  intros m L pv z ds gzh H HD.
  destruct H as (ds' & DQ & (S & p & gh & AT) & _ & LG & _).
  destruct AT as (_ & _ & _ & _ & _ & GZ & _).
  destruct DQ as (DR & _).
  destruct DR as (EQ & _).
  (*           speed fix: the gzhead field (6th of dcoreq's 45) by one projection, not a 45-way injection *)
  pose proof (f_equal (fun t => match t with (_, _, _, _, _, g, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => g end) EQ) as EG.
  cbv beta iota delta [DeflateDeq.dcoreq] in EG.
  unfold ZRepP.gzh_addr in GZ. destruct (ds_gzhead ds' =? 0) eqn:G0.
  - apply Z.eqb_eq in G0. assert (G : ds_gzhead ds = 0) by lia. split; [exact G|].
    destruct HD as (_ & HR & _).
    split; [intros E; exact (HR (or_introl E) G)|].
    split; [intros E; exact (HR (or_intror (or_introl E)) G)|].
    split; [intros E; exact (HR (or_intror (or_intror (or_introl E))) G)
           | intros E; exact (HR (or_intror (or_intror (or_intror E))) G)].
  - destruct GZ as (_ & GZ & _). discriminate GZ.
Qed.

Lemma rclient_range_sub : forall LB SP A n k n', rclient_range LB SP A n -> 0 <= k -> 0 <= n' -> k + n' <= n ->
  rclient_range LB SP (A + k) n'.
Proof.
  intros LB SP A n k n' H K0 N0 KN. destruct H as [H|[H|(b & Hb & H1 & H2)]].
  - left. lia.
  - right; left. lia.
  - right; right. exists b. split; [exact Hb| lia].
Qed.

Lemma zlength_rev_append_Z {A} (l acc : list A) : zlength (List.rev_append l acc) = zlength l + zlength acc.
Proof. unfold zlength. rewrite rev_append_rev, length_app, length_rev. lia. Qed.

Lemma c2_out_body : forall out_r (xr : list Z), List.rev_append (List.rev_append out_r xr) [] = List.rev_append xr [] ++ out_r.
Proof. intros out_r xr. rewrite !rev_append_rev, !app_nil_r, rev_app_distr, rev_involutive. reflexivity. Qed.

Lemma c2_out_step : forall s z l sl ip ai ao (o : list Z) x e,
  c2_out (mkC2 s z l sl ip ai ao (List.rev_append o (c2_out_rev x)) e) = c2_out x ++ o.
Proof. intros. unfold c2_out. cbn [c2_out_rev]. apply c2_out_body. Qed.

Lemma c2_y_regs : forall source x,
  c2_left (compress2_body source x) = c2_lf x /\ c2_sourceLen (compress2_body source x) = c2_sl x.
Proof.
  intros source x. rewrite c2_body_eq. destruct (deflate_m (c2_s x) (c2_zc source x) (c2_fl x)). split; reflexivity.
Qed.

(** the branch conditions the loop's code computes, on literal words *)
Lemma sx32_eqb0 : forall v, 0 <= v < 2^32 -> bv_eqb (sx32 (Z_to_bv 64 v)) (Z_to_bv 64 0) = (v =? 0).
Proof.
  intros v Hv. unfold sx32, bv_eqb. rewrite (unsigned_lit v) by lia. rewrite !unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec v 0) as [E|E].
  - subst v. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma land64_id : forall v, 0 <= v < 2^64 -> Z.land v 18446744073709551615 = v.
Proof. intros v Hv. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hv. Qed.

Lemma bv_ltu_lits : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof. intros a b Ha Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. reflexivity. Qed.

Lemma bv_eqb_lit0 : forall e, -2^63 <= e < 2^63 -> bv_eqb (Z_to_bv 64 e) (Z_to_bv 64 0) = (e =? 0).
Proof.
  intros e He. unfold bv_eqb. rewrite !unsigned_lit_wrap. change (2^64)%Z with 18446744073709551616%Z.
  destruct (Z.eqb_spec e 0) as [E|E].
  - subst e. reflexivity.
  - apply Z.eqb_neq. Z.div_mod_to_equations. lia.
Qed.

Lemma zlength_app_Z {A} (l1 l2 : list A) : zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. unfold zlength. rewrite length_app. lia. Qed.

Lemma Forall_skipn_c2 {A} (P : A -> Prop) n (l : list A) : Forall P l -> Forall P (skipn n l).
Proof.
  revert l. induction n as [|n IH]; intros l H; [exact H|].
  destruct l as [|a l]; [constructor|]. cbn. inversion H; subst. apply IH. assumption.
Qed.

Lemma rclient_range_shrink : forall LB SP A n n', rclient_range LB SP A n -> 0 <= n' <= n -> rclient_range LB SP A n'.
Proof.
  intros LB SP A n n' H N. destruct H as [H|[H|(b & Hb & H1 & H2)]].
  - left. exact H.
  - right; left. lia.
  - right; right. exists b. split; [exact Hb| lia].
Qed.

(** ** Frames for a call whose every window lies outside the image *)
Definition wout (W : list (Z * Z)) : Prop := Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W.

Lemma Forall_disjoint : forall W A n, Forall (fun iv : Z * Z => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros A n H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [exact H1| exact (IH A n H2)].
Qed.

Lemma wout_disjoint : forall W A n, wout W -> AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> disjoint_from W A n.
Proof.
  intros W A n H L1 L2. apply Forall_disjoint. eapply Forall_impl; [| exact H]. intros [l h] Hl. cbn [fst snd] in *. lia.
Qed.

Section ImgFrame.
  Context {rc : runConstT}.

  Lemma rw_cells_img_frame : forall (m m' : mem) W A cs,
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> wout W ->
    AddrP.img_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrP.img_hi -> rw_cells psegs m' A cs.
  Proof.
    intros m m' W A cs H MU WM WO L1 L2. eapply rw_cells_transport; [exact H| exact MU| exact WM| apply wout_disjoint; assumption].
  Qed.

  Lemma aef_cells_frame_out : forall (m m' : mem) W (d : dstate bptr DslZlib.zt DslZlib.zobj),
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegs m m' -> wout W ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m' d.
  Proof.
    intros m m' W d (A1 & A2 & A3 & rest & LR & A4) MU WM WO. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_img_frame; [exact A1| exact MU| exact WM| exact WO| lia| cbn; lia].
    - eapply rw_cells_img_frame; [exact A2| exact MU| exact WM| exact WO| lia| cbn; lia].
    - eapply rw_cells_img_frame; [exact A3| exact MU| exact WM| exact WO| lia| cbn; lia].
    - (*           speed fix: the extent cell's size by change, not cbn (cbn unfolds the schedule inside it) *)
      exists rest. split; [exact LR|]. eapply rw_cells_img_frame; [exact A4| exact MU| exact WM| exact WO| lia|].
      match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
  Qed.

  Lemma urelro_frame_out : forall (m m' : mem) W, ArmStmtP.prelro_cells0 m -> munch W m m' -> wout W ->
    ArmStmtP.prelro_cells0 m'.
  Proof.
    intros m m' W UR MU WO a Ha. rewrite <- (UR a Ha). unfold DP.RDriver_iface.PRELRO_LO, DP.RDriver_iface.PRELRO_HI in Ha.
    apply MU. unfold wz. rewrite unsigned_lit by lia. apply outside_of_forall.
    eapply Forall_impl; [| exact WO]. intros [l h] Hl. cbn [fst snd] in *. lia.
  Qed.
End ImgFrame.

Section C2.
  Context {rc : runConstT}.
  #[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
  (** the deflate contract over the zc stream at the trivial trep (                    (a),       ) *)
  (* C1p rider (                   ): DEF's stream is at the zc hooks AND a Z_NULL gzhead (srep_def_zc0P) *)
  Hypothesis DEF : ZdStmt2DP.deflate_stmtP ZcRep0P.srep_def_zc0P (fun _ _ _ _ => True).

  Variables (inb : list Z) (src dst dl dlc : Z) (LB LBx : list block) (L : N -> option block)
            (st : PState) (d : DS) (lo SP sp0 ab : Z) (errv : word) (m0 : mem) (frb : list byte) (B : list N).
  Hypothesis H_SP : SP + 160 = sp0.
  Hypothesis H_ATL : ATOP <= lo.
  Hypothesis H_LO : lo + ZD_STACK_P <= SP.
  Hypothesis H_AL : SP mod 16 = 0.
  Hypothesis H_AB : sp0 <= ab.
  Hypothesis H_AB47 : ab <= 2^47.
  Hypothesis H_INB : Forall (fun b => 0 <= b < 256) inb.
  Hypothesis H_INL : zlength inb < 2^31.
  Hypothesis H_SRC : 0 < src.
  Hypothesis H_DL : 0 <= dl < 2^31.
  Hypothesis H_DST : 0 < dst.
  Hypothesis H_DSTIMG : dst + dl <= AddrP.img_lo \/ AddrP.img_hi <= dst.
  Hypothesis H_DSTAB : dst + dl <= ab.
  (* the source from the byte below it (E7.0c's input clause,                    ) *)
  Hypothesis H_RSRC : rclient_range LB sp0 (src - 1) (zlength inb + 1).
  Hypothesis H_SRCAB : src + zlength inb <= ab.
  (* the dest from the byte below it (E7.0e's output clause,                     /       ) *)
  Hypothesis H_RDST : rclient_range LB sp0 (dst - 1) (dl + 1).
  Hypothesis H_RDLC : rclient_range LB sp0 dlc 8.
  Hypothesis H_AP1 : src + zlength inb <= dst - 1 \/ dst + dl <= src - 1.
  Hypothesis H_AP2 : dlc + 8 <= dst \/ dst + dl <= dlc.
  Hypothesis H_SUB : forall blk, In blk LB -> In blk LBx.
  Hypothesis H_BLK : forall b blk, L b = Some blk -> In blk LBx /\ ~ In blk LB.

  (** the dest itself, from its client range from the byte below *)
  Lemma c2_rdst : rclient_range LB sp0 dst dl.
  Proof.
    pose proof (rclient_range_sub _ _ _ _ 1 dl H_RDST ltac:(lia) ltac:(pose proof H_DL; lia) ltac:(lia)) as R.
    replace (dst - 1 + 1) with dst in R by ring. exact R.
  Qed.

  (** the model's bookkeeping across passes (input = |inb|, output room = dl; after the first pass nothing is left to
      refill) *)
  Definition c2_book (x : c2st) : Prop :=
    0 <= c2_in_pos x /\ 0 <= c2_avail_in x /\ 0 <= c2_sourceLen x /\ c2_in_pos x + c2_avail_in x + c2_sourceLen x = zlength inb
    /\ 0 <= c2_avail_out x /\ 0 <= c2_left x /\ zlength (c2_out x) + c2_avail_out x + c2_left x = dl
    /\ (c2_avail_out x = 0 \/ c2_left x = 0) /\ (c2_avail_in x = 0 \/ c2_sourceLen x = 0)
    /\ Forall (fun b => 0 <= b < 256) (c2_out x).

  (** the memory at a pass boundary; [ai] / [ao] are the cursor cells' avail values (the pass's own after its refills) *)
  Definition c2_mem (x : c2st) (ai ao : Z) (m : mem) : Prop :=
    ZdRepP.srep_def_h ZRepP.HK_ZC m L (fun _ => None) SP (c2_z x) (c2_s x)
    /\ zs_cursors m SP (src + c2_in_pos x) ai (dst + zlength (c2_out x)) ao
    /\ rw_cells psegs m dst [CB (length (c2_out x)) (to_bytes (c2_out x))]
    /\ (exists junk, rw_cells psegs m (dst + zlength (c2_out x)) [CB (Z.to_nat (dl - zlength (c2_out x))) junk])
    /\ mem_inv psegs m /\ stk psegs m lo SP /\ ArmStmtP.prelro_cells0 m
    /\ bytes_at psegs m src (to_bytes inb)
    /\ rw_cells psegs m (SP + 112) [CB 48 frb]
    /\ wr_at psegs m SP 112
    /\ rw_cells psegs m dlc [C8 (Z_to_bv 64 0)]
    /\ RHEAP st LBx m /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab
    /\ rpres LB sp0 (ZcStmtDP.zcX dst dl dlc 0) m0 m
    (* E7.0f (deflate_stmtP r12): the header progress against the zc stream's record (gzhead 0); init gives it
       (hdrp_LM), each deflate call keeps it *)
    /\ DeflateHdrpDef.HDRP (hd_lookup (zt_heads DslZlib.zt_init) 0) (c2_s x).

  (** the refills, from the bookkeeping: the call's input is the rest of the source, its room the rest of dl, and the
      flush is Z_FINISH (sourceLen fits one refill) *)
  Lemma c2_refill : forall x, c2_book x ->
    c2_in_pos x + c2_ai x = zlength inb /\ c2_ao x = dl - zlength (c2_out x) /\ c2_lf x = 0 /\ c2_sl x = 0
    /\ c2_fl x = Z_FINISH /\ 0 <= c2_ai x /\ 0 <= c2_ao x.
  Proof.
    intros x (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    assert (ZO : 0 <= zlength (c2_out x)) by (unfold zlength; lia).
    assert (AI : c2_ai x = zlength inb - c2_in_pos x /\ c2_sl x = 0).
    { unfold c2_sl, c2_ai. destruct (c2_avail_in x =? 0) eqn:EI; cbv iota.
      - apply Z.eqb_eq in EI. destruct (C2_MAX <? c2_sourceLen x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold C2_MAX in LT. lia.
        + lia.
      - apply Z.eqb_neq in EI. destruct B9 as [B9|B9]; [contradiction| lia]. }
    assert (AO : c2_ao x = dl - zlength (c2_out x) /\ c2_lf x = 0).
    { unfold c2_lf, c2_ao. destruct (c2_avail_out x =? 0) eqn:EO; cbv iota.
      - apply Z.eqb_eq in EO. destruct (C2_MAX <? c2_left x) eqn:LT; cbv iota.
        + apply Z.ltb_lt in LT. unfold C2_MAX in LT. lia.
        + lia.
      - apply Z.eqb_neq in EO. destruct B8 as [B8|B8]; [contradiction| lia]. }
    destruct AI as [AI SL]. destruct AO as [AO LF].
    assert (FL : c2_fl x = Z_FINISH) by (unfold c2_fl; rewrite SL; reflexivity).
    repeat split; lia.
  Qed.

  (** where a client byte of [LB] lies: the caller's frames, the image's client statics, a caller block *)
  Lemma rcr_where : forall A n a, rclient_range LB sp0 A n -> A <= a < A + n ->
    sp0 <= a \/ (AddrP.seg2_lo <= a < AddrP.img_hi) \/ (exists b, In b LB /\ blk_addr b <= a < blk_addr b + blk_size b).
  Proof.
    intros A n a H Ha. destruct H as [H|[H|(b & Hb & H1 & H2)]]; [left; lia| right; left; lia| right; right; exists b; split; [exact Hb| lia]].
  Qed.

  (** what every window of a call's footprint satisfies: outside the image, below ab, a write that keeps the heap, and
      apart from the frame's rest [SP + 112, sp0) *)
  Definition c2P (iv : Z * Z) : Prop :=
    (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) /\ snd iv <= ab /\ rclient_write_ok LBx iv
    /\ (SP + 160 <= fst iv \/ snd iv <= SP + 112).

  (** the footprint of a deflate call on the stream at [SP] writing the rest of dst from [dst + k] *)
  Lemma c2_win : forall (m : mem) (ids : list N) (k cap : Z),
    RHEAP st LBx m -> 0 <= k -> cap = dl - k -> k <= dl ->
    Forall c2P ((SP, SP + ZSTRM_SIZE) :: blk_ivls L ids ++ [(dst + k, dst + k + cap)] ++ [(lo, SP)]).
  Proof.
    intros m ids k cap HP K0 EC KD. subst cap.
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP H_AB. lia. }
    clear AL. unfold c2P, rclient_write_ok. constructor; [| apply Forall_app; split; [| apply Forall_app; split]].
    - cbn [fst snd]. unfold ZSTRM_SIZE. clear - SPB. split; [right; lia|]. split; [lia|]. split; [left; lia| right; lia].
    - apply Forall_blk_ivls. intros b blk _ Hb. cbn [fst snd].
      destruct (H_BLK b blk Hb) as [IX _].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
      split; [exact R5|]. split; [clear - R4 SPB; lia|].
      split; [right; right; exists blk; split; [exact IX| split; apply Z.le_refl]| right; clear - R4 SPB; lia].
    - constructor; [| constructor]. cbn [fst snd].
      pose proof H_DSTIMG as DI. pose proof H_DSTAB as DA. pose proof c2_rdst as RD.
      destruct RD as [X|[(X1 & X2 & X3 & X4 & X5 & X6)|(b & Hb & X1 & X2)]].
      + clear - X DI DA SPB K0 KD. split; [lia|]. split; [lia|]. split; [left; lia| left; lia].
      + clear - X1 X2 X3 X5 X6 DI DA SPB K0 KD. split; [lia|]. split; [lia|]. split; [right; left; lia| right; lia].
      + pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R4 & _).
        split; [clear - DI K0 KD; lia|]. split; [clear - DA K0 KD; lia|].
        split; [right; right; exists b; split; [exact (H_SUB b Hb)| clear - X1 X2 K0 KD; lia]| right; clear - X2 R4 SPB K0 KD; lia].
    - constructor; [| constructor]. cbn [fst snd]. clear - SPB. split; [right; lia|]. split; [lia|]. split; [left; lia| right; lia].
  Qed.

  (** the refills store into the stream's two avail cells only; everything else of a pass boundary is kept *)
  Lemma c2_mem_refill : forall (x : c2st) (ai ao ai' ao' : Z) (m m' : mem),
    c2_book x -> c2_mem x ai ao m -> munch [(SP + 8, SP + 12); (SP + 32, SP + 36)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' lo SP ->
    rw_cells psegs m' (SP + 8) [C4 (Z_to_bv 64 ai')] -> rw_cells psegs m' (SP + 32) [C4 (Z_to_bv 64 ao')] ->
    c2_mem x ai' ao' m'.
  Proof.
    intros x ai ao ai' ao' m m' BK MM MU WM MI' ST' AI' AO'.
    pose proof BK as (_ & _ & _ & _ & B5 & B6 & B7 & _).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & AEF & ERR & AUX & PR & HD).
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP H_AB H_AB47. lia. }
    assert (ZO : 0 <= zlength (c2_out x)) by (clear - x; unfold zlength; lia).
    assert (ZOL : zlength (c2_out x) <= dl) by (clear - B5 B6 B7; lia).
    assert (WF : Forall c2P [(SP + 8, SP + 12); (SP + 32, SP + 36)]).
    { unfold c2P, rclient_write_ok. constructor; [| constructor; [| constructor]]; cbn [fst snd]; clear - SPB;
        (split; [right; lia|]; split; [lia|]; split; [left; lia| right; lia]). }
    assert (WOUT : wout [(SP + 8, SP + 12); (SP + 32, SP + 36)])
      by (eapply Forall_impl; [| exact WF]; intros iv (P1 & _); exact P1).
    destruct CUR as (CNI & CAI & CNO & CAO).
    assert (CNI' : rw_cells psegs m' (SP + AddrP.o_z_stream__next_in) [C8 (Z_to_bv 64 (src + c2_in_pos x))]).
    { eapply rw_cells_transport; [exact CNI| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (CNO' : rw_cells psegs m' (SP + AddrP.o_z_stream__next_out) [C8 (Z_to_bv 64 (dst + zlength (c2_out x)))]).
    { eapply rw_cells_transport; [exact CNO| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (SR' : ZdRepP.srep_def_h ZRepP.HK_ZC m' L (fun _ => None) SP (c2_z x) (c2_s x)).
    { apply (ZdLawsHkP.curf_hkP ZRepP.HK_ZC m m' L (fun _ => None) SP (c2_z x) (c2_s x) ltac:(cbv; discriminate) SR).
      - intros a HA. apply MU.
        assert (AR : 0 <= a < 2^47 /\ ~ (SP + 8 <= a < SP + 12) /\ ~ (SP + 32 <= a < SP + 36)).
        { destruct HA as [[HS HC]|(b & blk & _ & Hb & Hr)].
          - unfold LibRepP.fp_strm in HS. unfold ZRepLawsP.cur_ivlP in HC.
            match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
            clear - HS HC SPB. lia.
          - destruct (H_BLK b blk Hb) as [IX _].
            pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (R1 & _ & _ & R4 & _).
            clear - Hr R1 R4 SPB. lia. }
        rewrite wa_unsigned by (clear - AR; lia). cbn [outside]. clear - AR. tauto.
      - exists (Z_to_bv 64 (src + c2_in_pos x)), (Z_to_bv 64 ai'), (Z_to_bv 64 (dst + zlength (c2_out x))), (Z_to_bv 64 ao').
        unfold ZRepLawsP.zs_curwP. split; [exact CNI'|]. split; [exact AI'|]. split; [exact CNO'| exact AO']. }
    assert (R0 : rpres LBx sp0 (fun _ => False) m m').
    { apply (rpres_of_munch st LBx sp0 lo (fun _ => False) _ m m' HP MU WM); [| exact H_ATL| clear - SPB; lia].
      constructor; [| constructor; [| constructor]]; cbn [fst snd]; right; clear - SPB; lia. }
    assert (R : rpres LB sp0 (fun _ => False) m m') by (eapply rpres_weaken; [exact R0| apply Z.le_refl| exact H_SUB| tauto]).
    assert (OPRE' : rw_cells psegs m' dst [CB (length (c2_out x)) (to_bytes (c2_out x))]).
    { eapply rpres_rw_cells; [exact R| exact OPRE| | intros a _ []].
      eapply rclient_range_shrink; [exact c2_rdst|]. cbn [cells_size csize]. clear - ZO ZOL. unfold zlength in *. lia. }
    assert (OROOM' : rw_cells psegs m' (dst + zlength (c2_out x)) [CB (Z.to_nat (dl - zlength (c2_out x))) junk]).
    { eapply rpres_rw_cells; [exact R| exact OROOM| | intros a _ []].
      apply (rclient_range_sub _ _ _ _ _ _ c2_rdst); cbn [cells_size csize]; clear - ZO ZOL; lia. }
    assert (INB' : bytes_at psegs m' src (to_bytes inb)).
    { eapply rpres_bytes_at; [exact R| exact INB| | intros a _ []].
      unfold to_bytes. rewrite length_map. replace src with (src - 1 + 1) at 1 by ring.
      apply (rclient_range_sub _ _ _ _ _ _ H_RSRC); [apply Z.le_0_1| apply Nat2Z.is_nonneg|].
      unfold zlength. rewrite Z.add_comm. apply Z.le_refl. }
    assert (DLC' : rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)]) by (eapply rpres_rw_cells; [exact R| exact DLC| exact H_RDLC| intros a _ []]).
    assert (FRR' : rw_cells psegs m' (SP + 112) [CB 48 frb]).
    { eapply rw_cells_transport; [exact FRR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize].
      repeat split; clear - SPB; lia. }
    assert (WRS' : wr_at psegs m' SP 112).
    { destruct WRS as (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|]. intros i Hi. apply WM. apply W3. exact Hi. }
    assert (HP' : RHEAP st LBx m').
    { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      eapply Forall_impl; [| exact WF]. intros iv (_ & _ & P3 & _). exact P3. }
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
      eapply Forall_impl; [| exact WF]. intros [l h] (P1 & P2 & _ & _). cbn [fst snd] in *. unfold RAUXV_CELL.
      split; [exact P2| clear - P1; lia]. }
    assert (UR' : ArmStmtP.prelro_cells0 m') by exact (urelro_frame_out m m' _ UR MU WOUT).
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (aef_cells_frame_out m m' _ d AEF MU WM WOUT).
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_img_frame; [exact ERR| exact MU| exact WM| exact WOUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (PR' : rpres LB sp0 (ZcStmtDP.zcX dst dl dlc 0) m0 m').
    { eapply rpres_trans; [exact PR|]. eapply rpres_weaken; [exact R| apply Z.le_refl| intros b Hb; exact Hb| intros a []]. }
    unfold c2_mem. split; [exact SR'|].
    split; [unfold zs_cursors; split; [exact CNI'|]; split; [exact AI'|]; split; [exact CNO'| exact AO']|].
    split; [exact OPRE'|]. split; [exists junk; exact OROOM'|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact UR'|]. split; [exact INB'|]. split; [exact FRR'|].
    split; [exact WRS'|]. split; [exact DLC'|]. split; [exact HP'|]. split; [exact AEF'|]. split; [exact ERR'|].
    split; [exact AUX'| split; [exact PR'| exact HD]].
  Qed.

  (** E7.0c's input clause at a pass's call: from the byte below next_in to the source's end, the bytes are the
      caller's, so apart from the stream and its blocks *)
  Lemma c2_in_apart : forall (m : mem) (ids : list N) a, RHEAP st LBx m -> src - 1 <= a < src + zlength inb ->
    ~ fp_strm SP a /\ ~ fp_blks L ids a.
  Proof.
    intros m ids a HP Ha.
    pose proof (@ATOP_lo rc) as AL.
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP. lia. }
    pose proof H_RSRC as RS. split.
    - unfold fp_strm. intros HS.
      match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
      destruct RS as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      + clear - X Ha HS SPB. lia.
      + clear - X1 X2 Ha HS SPB. lia.
      + pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R4 & _).
        clear - X1 X2 Ha HS R4 SPB. lia.
    - intros (b & blk & _ & Hb & Hr). destruct (H_BLK b blk Hb) as [IX NIN].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
      destruct RS as [X|[(X1 & X2 & _)|(b' & Hb' & X1 & X2)]].
      + clear - X Ha Hr R4 SPB. lia.
      + clear - X1 X2 Ha Hr R5. lia.
      + assert (NE : blk_id b' <> blk_id blk).
        { intros E. apply NIN.
          rewrite <- (nodup_map_eq blk_id LBx b' blk (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (H_SUB b' Hb') IX E).
          exact Hb'. }
        pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (H_SUB b' Hb') IX NE) as DJ.
        clear - X1 X2 Ha Hr DJ. lia.
  Qed.

  (** ** One deflate call of the loop: from deflate's entry (the pass's refills done: the cursors hold [c2_ai] /
      [c2_ao], a1 the flush) to its return, with the next pass boundary's facts for [compress2_body inb x] *)
  Lemma c2_call : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    (forall (m' : mem) (fc' : bv 32) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       c2_book (compress2_body inb x) ->
       c2_mem (compress2_body inb x) (c2_avail_in (compress2_body inb x)) (c2_avail_out (compress2_body inb x)) m' ->
       frm0 fc' -> -2^31 <= c2_err (compress2_body inb x) < 2^31 ->
       evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (c2_err (compress2_body inb x)))
                            a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F (ret_pc ra) fc' None m' (seg_rom psegs))) ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 SP) (Z_to_bv 64 (c2_fl x)) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 P_DEFLATE) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB RAE FRM K.
    pose proof (@ATOP_lo rc) as AL.
    destruct (c2_refill x BK) as (RI & RO & RLF & RSL & RFL & AI0 & AO0).
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    destruct MM as (SR & CUR & OPRE & (junk & OROOM) & MI & ST & UR & INB & FRR & WRS & DLC & HP & AEF & ERR & AUX & PR & HD).
    pose proof (srep_zc_nohdr _ _ _ _ _ _ SR HD) as (G0 & N1 & N2 & N3 & N4).
    assert (SPB : AddrP.img_hi < ATOP /\ ATOP <= lo /\ lo + 16384 <= SP /\ SP + 160 = sp0 /\ sp0 <= ab /\ ab <= 2^47).
    { pose proof H_LO as X. unfold ZD_STACK_P in X. clear - AL X H_ATL H_SP H_AB H_AB47. lia. }
    assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; clear - SPB; lia).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear - x; unfold zlength; lia).
    assert (ZOL : zlength (c2_out x) <= dl) by (clear - B5 B6 B7; lia).
    set (cin := zfirstn (c2_ai x) (zskipn (c2_in_pos x) inb)).
    assert (LCIN : zlength cin = c2_ai x).
    { subst cin. clear - RI B1 B4 AI0. unfold zfirstn, zskipn, zlength in *. rewrite length_firstn, length_skipn. lia. }
    assert (CINB : cin = zskipn (c2_in_pos x) inb).
    { subst cin. unfold zfirstn, zskipn. apply firstn_all2. rewrite length_skipn. clear - RI B1 B4 AI0. unfold zlength in *. lia. }
    assert (BIN : bytes_at psegs m (src + c2_in_pos x) (to_bytes cin)).
    { rewrite CINB. unfold zskipn, to_bytes. pose proof INB as X. unfold to_bytes in X.
      rewrite <- (firstn_skipn (Z.to_nat (c2_in_pos x)) inb), map_app in X.
      apply (proj1 (bytes_at_app _ _ _ _ _)) in X. destruct X as [_ X].
      rewrite length_map, length_firstn in X.
      replace (src + c2_in_pos x) with (src + Z.of_nat (Nat.min (Z.to_nat (c2_in_pos x)) (length inb))); [exact X|].
      clear - B1 B4 RI AI0. unfold zlength in *. lia. }
    assert (CBY : Forall (fun b => 0 <= b < 256) cin).
    { rewrite CINB. unfold zskipn. apply Forall_skipn_c2. exact H_INB. }
    assert (CLEN : zlength cin < 2^31) by (rewrite LCIN; clear - RI B1 AI0 H_INL; lia).
    assert (LBlo : forall b, In b LB -> blk_addr b + blk_size b <= ATOP).
    { intros b Hb. pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP (H_SUB b Hb)) as (_ & _ & _ & R & _). exact R. }
    assert (ODST : sp0 <= dst - 1 \/ dst + dl <= ATOP).
    { pose proof H_RDST as RD. destruct RD as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      - left. exact X.
      - right. clear - X2 SPB. lia.
      - right. pose proof (LBlo b Hb) as Y. clear - X2 Y. lia. }
    (* ---- the deflate call's premises ---- *)
    assert (ZPRE : zd_pre m lo (Z_to_bv 64 SP) ra fc).
    { unfold zd_pre. rewrite SPU. split; [exact MI|]. split; [exact ST|]. split; [exact H_LO|]. split; [exact H_AL|].
      split; [exact RAE| exact FRM]. }
    assert (SAP : stk_apart L SP (c2_s x) lo (Z_to_bv 64 SP)).
    { unfold stk_apart, strm_ivls. rewrite SPU. constructor; [cbn [fst snd]; left; apply Z.le_ge, Z.le_refl|].
      apply Forall_blk_ivls. intros b blk _ Hb. cbn [fst snd]. right.
      destruct (H_BLK b blk Hb) as [IX _].
      pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & _). clear - R4 SPB. lia. }
    assert (PVIMG : SP + 112 <= AddrP.img_lo \/ AddrP.img_hi <= SP) by (right; clear - SPB; lia).
    assert (CUR' : zs_cursors m SP (src + c2_in_pos x) (zlength cin) (dst + zlength (c2_out x)) (c2_ao x))
      by (rewrite LCIN; exact CUR).
    assert (OROOM' : rw_cells psegs m (dst + zlength (c2_out x)) [CB (Z.to_nat (c2_ao x)) junk]) by (rewrite RO; exact OROOM).
    assert (OCAP : 0 <= c2_ao x < 2^31) by (rewrite RO; clear - ZO ZOL H_DL; lia).
    assert (OIMG : dst + zlength (c2_out x) + c2_ao x <= AddrP.img_lo \/ AddrP.img_hi <= dst + zlength (c2_out x))
      by (rewrite RO; clear - ZO H_DSTIMG; lia).
    assert (OPOS : 0 < dst + zlength (c2_out x)) by (clear - ZO H_DST; lia).
    assert (OSTK : bv_unsigned (Z_to_bv 64 SP) <= dst + zlength (c2_out x) \/ dst + zlength (c2_out x) + c2_ao x <= lo)
      by (rewrite SPU, RO; clear - ZO ODST SPB; lia).
    assert (FLR : Z_NO_FLUSH <= c2_fl x <= Z_TREES) by (rewrite RFL; cbv; split; discriminate).
    (* E7.0: the guard's no, from the window *)
    assert (GRD : ZArmsD.dslp_deflate_bad (hd_lookup (zt_heads DslZlib.zt_init) (ds_gzhead (c2_s x))) (c2_s x) (zlength cin)
                    (c2_ao x) (c2_fl x) = false) by (unfold ZArmsD.dslp_deflate_bad; rewrite WB; reflexivity).
    (* E7.0b / c: the input buffer, from the byte below it *)
    assert (IPOS : 0 < src + c2_in_pos x) by (clear - H_SRC B1; lia).
    assert (ISTK : bv_unsigned (Z_to_bv 64 SP) <= src + c2_in_pos x \/ src + c2_in_pos x + zlength cin <= lo).
    { rewrite SPU, LCIN. pose proof H_RSRC as RS. destruct RS as [X|[(X1 & X2 & _)|(b & Hb & X1 & X2)]].
      - left. clear - X SPB B1. lia.
      - right. clear - X2 SPB RI B1. lia.
      - right. pose proof (LBlo b Hb) as Y. clear - X2 Y SPB RI B1. lia. }
    assert (IAP : forall a, src + c2_in_pos x - 1 <= a < src + c2_in_pos x + zlength cin ->
              ~ fp_strm SP a /\ ~ fp_blks L (def_blks (c2_s x)) a).
    { intros a Ha. rewrite LCIN in Ha. apply (c2_in_apart m (def_blks (c2_s x)) a HP). clear - Ha RI B1. lia. }
    assert (B63 : bv_unsigned (Z_to_bv 64 SP) <= 2^63 /\ SP + ZSTRM_SIZE <= 2^63 /\ src + c2_in_pos x + zlength cin < 2^63
                  /\ dst + zlength (c2_out x) + c2_ao x <= 2^63).
    { rewrite SPU, LCIN, RO. unfold ZSTRM_SIZE. clear - SPB RI B1 H_SRCAB H_DSTAB ZO. lia. }
    destruct B63 as (B631 & B632 & B633 & B634).
    (* E7.0e: the output from the byte below it *)
    assert (OAP : forall a, dst + zlength (c2_out x) - 1 <= a < dst + zlength (c2_out x) + c2_ao x ->
              ~ fp_strm SP a /\ ~ fp_blks L (def_blks (c2_s x)) a /\ ~ (src + c2_in_pos x - 1 <= a < src + c2_in_pos x + zlength cin)).
    { intros a Ha. rewrite RO in Ha. rewrite LCIN.
      assert (Hd : dst - 1 <= a < dst + dl) by (clear - Ha ZO; lia).
      split; [| split].
      - unfold fp_strm. intros HS.
        match type of HS with _ <= _ < _ + ?c => assert (E112 : c = 112) by reflexivity; rewrite E112 in HS end.
        clear - HS Hd ODST SPB. lia.
      - intros (b & blk & _ & Hb & Hr). destruct (H_BLK b blk Hb) as [IX NIN].
        pose proof (DP.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HP IX) as (_ & _ & _ & R4 & R5).
        pose proof H_RDST as RD. destruct RD as [X|[(X1 & X2 & _)|(b' & Hb' & X1 & X2)]].
        + clear - X Hd Hr R4 SPB. lia.
        + clear - X1 X2 Hd Hr R5. lia.
        + assert (NE : blk_id b' <> blk_id blk).
          { intros E. apply NIN.
            rewrite <- (nodup_map_eq blk_id LBx b' blk (DP.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) (H_SUB b' Hb') IX E).
            exact Hb'. }
          pose proof (DP.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP (H_SUB b' Hb') IX NE) as DJ.
          clear - X1 X2 Hd Hr DJ. lia.
      - clear - Hd H_AP1 RI B1 AI0. lia. }
    (* ---- the model's pass: the call is deflate_m (gzhead 0), then the update ---- *)
    destruct (deflate_m (c2_s x) (mkZCall cin (c2_ao x) (c2_z x)) (c2_fl x)) as [s' r] eqn:EDM.
    assert (EY : compress2_body inb x = mkC2 s' (zr_strm r) (c2_lf x) (c2_sl x) (c2_in_pos x + zr_consumed r)
                   (c2_ai x - zr_consumed r) (c2_ao x - zlength (zr_output r)) (List.rev_append (zr_output r) (c2_out_rev x))
                   (zr_rc r)).
    { rewrite c2_body_eq. unfold c2_zc. change (zfirstn (c2_ai x) (zskipn (c2_in_pos x) inb)) with cin. rewrite EDM.
      reflexivity. }
    rewrite EY in K.
    (* E7.0f: HDRP at the stream's record (gzhead 0); the NUL / extra_len premise is vacuous; r12b's munch frame holds
       at the trivial trep *)
    assert (HD1 : DeflateHdrpDef.HDRP (hd_lookup (zt_heads DslZlib.zt_init) (ds_gzhead (c2_s x))) (c2_s x)) by (rewrite G0; exact HD).
    eapply evt_cut.
    { exact (DEF L (fun _ => None) [] DslZlib.zt_init m F fc ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo SP (c2_fl x) (src + c2_in_pos x) (dst + zlength (c2_out x))
                 (c2_ao x) cin (c2_z x) (c2_s x) junk (conj SR G0) I ZPRE SAP UR H_ATL PVIMG CUR' BIN CBY CLEN OROOM' OCAP OIMG OPOS OSTK
                 FLR GRD IPOS ISTK IAP OAP B631 B632 B633 B634 HD1 (fun NZ => False_ind _ (NZ G0)) (fun _ _ => I)). }
    cbv beta. intros ms1 POST.
    rewrite (ZcModel.deflate_gm_null _ _ _ _ G0 N1 N2 N3 N4), EDM in POST. cbv beta iota in POST. unfold zd_ret in POST.
    destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RC
                      & MU & WM & MI' & ST' & (SR' & _) & CUR2 & (junk' & OUT2) & CONS & OLEN & OBY & HDP).
    rewrite G0 in HDP.
    rewrite SPU in ST', MU.
    (* ---- the frame: the call's footprint ---- *)
    pose proof (c2_win m (def_blks (c2_s x)) (zlength (c2_out x)) (c2_ao x) HP ZO RO ZOL) as WALL.
    assert (MU0 : munch ((SP, SP + ZSTRM_SIZE) :: blk_ivls L (def_blks (c2_s x))
                         ++ [(dst + zlength (c2_out x), dst + zlength (c2_out x) + c2_ao x)] ++ [(lo, SP)]) m m').
    { unfold strm_ivls in MU. rewrite <- app_assoc in MU. exact MU. }
    set (W0 := (SP, SP + ZSTRM_SIZE) :: blk_ivls L (def_blks (c2_s x))
                 ++ [(dst + zlength (c2_out x), dst + zlength (c2_out x) + c2_ao x)] ++ [(lo, SP)]) in *.
    assert (WOUT : wout W0) by (eapply Forall_impl; [| exact WALL]; intros iv (P1 & _); exact P1).
    assert (HP' : RHEAP st LBx m').
    { eapply DP.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU0| exact WM|].
      eapply Forall_impl; [| exact WALL]. intros iv (_ & _ & P3 & _). exact P3. }
    assert (AUX' : rauxv_ok m' ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MU0| exact WM|].
      eapply Forall_impl; [| exact WALL]. intros [l h] (P1 & P2 & _ & _). cbn [fst snd] in *. unfold RAUXV_CELL.
      split; [exact P2| clear - P1; lia]. }
    assert (FRR' : rw_cells psegs m' (SP + 112) [CB 48 frb]).
    { eapply rw_cells_transport; [exact FRR| exact MU0| exact WM|]. apply Forall_disjoint.
      eapply Forall_impl; [| exact WALL]. intros [l h] (_ & _ & _ & P4). cbn [fst snd cells_size csize] in *. clear - P4. lia. }
    assert (UR' : ArmStmtP.prelro_cells0 m') by exact (urelro_frame_out m m' W0 UR MU0 WOUT).
    assert (AEF' : aef_cells psegs PAEF_BLOCK PAEF_EXT m' d) by exact (aef_cells_frame_out m m' W0 d AEF MU0 WM WOUT).
    assert (ERR' : rw_cells psegs m' RERRNO [C4 errv]).
    { eapply rw_cells_img_frame; [exact ERR| exact MU0| exact WM| exact WOUT| unfold RERRNO; lia| unfold RERRNO; cbn; lia]. }
    assert (WRS' : wr_at psegs m' SP 112).
    { destruct WRS as (W1 & W2 & W3). split; [exact W1|]. split; [exact W2|]. intros i Hi. apply WM. apply W3. exact Hi. }
    (* ---- the caller's bytes outside the output window ---- *)
    set (XO := fun a => dst + zlength (c2_out x) <= a < dst + dl).
    assert (R1 : rpres LB sp0 XO m m').
    { eapply (rpres_of_strm_munch st LB LBx L (def_blks (c2_s x)) m m' lo SP sp0 (dst + zlength (c2_out x)) (c2_ao x) XO HP H_SUB);
        [intros b blk _ Hb; exact (H_BLK b blk Hb)| clear - SPB; lia| exact H_ATL| clear - SPB; lia| | exact MU0| exact WM].
      intros a Ha. unfold XO. rewrite RO in Ha. clear - Ha. lia. }
    assert (OPRE' : rw_cells psegs m' dst [CB (length (c2_out x)) (to_bytes (c2_out x))]).
    { eapply rpres_rw_cells; [exact R1| exact OPRE| |].
      - eapply rclient_range_shrink; [exact c2_rdst|]. cbn [cells_size csize]. clear - ZO ZOL. unfold zlength in *. lia.
      - intros a Ha. unfold XO. cbn [cells_size csize] in Ha. clear - Ha. unfold zlength. lia. }
    assert (INB' : bytes_at psegs m' src (to_bytes inb)).
    { eapply rpres_bytes_at; [exact R1| exact INB| |].
      - unfold to_bytes. rewrite length_map. replace src with (src - 1 + 1) at 1 by ring.
        apply (rclient_range_sub _ _ _ _ _ _ H_RSRC); [apply Z.le_0_1| apply Nat2Z.is_nonneg|].
        unfold zlength. rewrite Z.add_comm. apply Z.le_refl.
      - intros a Ha. unfold XO. unfold to_bytes in Ha. rewrite length_map in Ha. clear - Ha H_AP1 ZO. unfold zlength in *. lia. }
    assert (DLC' : rw_cells psegs m' dlc [C8 (Z_to_bv 64 0)]).
    { eapply rpres_rw_cells; [exact R1| exact DLC| exact H_RDLC|].
      intros a Ha. unfold XO. cbn [cells_size csize] in Ha. clear - Ha H_AP2 ZO. lia. }
    assert (PR' : rpres LB sp0 (ZcStmtDP.zcX dst dl dlc 0) m0 m').
    { eapply rpres_trans; [exact PR|]. eapply rpres_weaken; [exact R1| apply Z.le_refl| intros b Hb; exact Hb|].
      intros a Xa. unfold XO in Xa. unfold ZcStmtDP.zcX. left. clear - Xa ZO. lia. }
    (* ---- the output: the old bytes, then the call's ---- *)
    apply (proj1 (Malloc_ifaceP.rw_cells_app psegs m' _ [_] [_])) in OUT2. destruct OUT2 as [O1 O2].
    cbn [cells_size csize] in O2.
    assert (OC : rw_cells psegs m' dst [CB (length (c2_out x ++ zr_output r)) (to_bytes (c2_out x ++ zr_output r))]).
    { assert (OC2 : rw_cells psegs m' dst ([CB (length (c2_out x)) (to_bytes (c2_out x))]
                                            ++ [CB (length (zr_output r)) (to_bytes (zr_output r))])).
      { apply (proj2 (Malloc_ifaceP.rw_cells_app psegs m' dst _ _)). split; [exact OPRE'|]. cbn [cells_size csize].
        replace (dst + Z.of_nat (length (c2_out x) + 0)) with (dst + zlength (c2_out x)) by (unfold zlength; rewrite Nat.add_0_r; ring).
        exact O1. }
      pose proof (rw_cells_merge psegs m' dst [] [CB (length (c2_out x)) (to_bytes (c2_out x));
                                                  CB (length (zr_output r)) (to_bytes (zr_output r))] [] OC2) as OM.
      cbn [app cells_size cells_bytes csize cbytes] in OM. rewrite Nat.add_0_r, app_nil_r in OM.
      unfold to_bytes in OM |- *. rewrite length_app, map_app. exact OM. }
    (* ---- the next pass boundary ---- *)
    refine (K m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' _ _ FRM' _).
    - unfold c2_book. rewrite c2_out_step. cbn [c2_in_pos c2_avail_in c2_sourceLen c2_avail_out c2_left].
      rewrite RLF, RSL, zlength_app_Z. rewrite LCIN in CONS.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      all: try (clear - B1 CONS RI RO OLEN ZO; lia).
      apply Forall_app. split; [exact B10| exact OBY].
    - unfold c2_mem. rewrite c2_out_step. cbn [c2_s c2_z c2_in_pos c2_avail_in c2_avail_out].
      rewrite zlength_app_Z.
      split; [exact SR'|].
      split; [rewrite LCIN in CUR2; rewrite !Z.add_assoc; exact CUR2|].
      split; [exact OC|].
      split.
      { exists junk'. rewrite RO in O2.
        replace (dst + (zlength (c2_out x) + zlength (zr_output r)))
          with (dst + zlength (c2_out x) + Z.of_nat (length (zr_output r) + 0)) by (unfold zlength; rewrite Nat.add_0_r; ring).
        replace (dl - (zlength (c2_out x) + zlength (zr_output r))) with (dl - zlength (c2_out x) - zlength (zr_output r)) by ring.
        exact O2. }
      do 11 (split; [eassumption|]). split; [exact PR'| exact HDP].
    - exact RC.
  Qed.

  (** what follows a pass: the loop head for the next state on Z_OK, the exit (+0xe8, a0 = the code) otherwise *)
  Definition c2_K (Q : machine_state -> Prop) (y : c2st) (F : bvmap 5 word) (gp tp s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (m' : mem) (fc' : bv 32) (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      c2_book y -> c2_mem y (c2_avail_in y) (c2_avail_out y) m' -> frm0 fc' -> -2^31 <= c2_err y < 2^31 ->
      (c2_err y = Z_OK ->
       evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                            a0' a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y)) (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX)
                            s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                       F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x100))) fc' None m' (seg_rom psegs)))
      /\ (c2_err y <> Z_OK ->
          evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                               (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y))
                               (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x10c))) fc' None m' (seg_rom psegs))).

  (** call site 1 (+0x80: seqz a1,s1 ; slli ; mv a0,sp ; jal deflate), the refills done, then +0x90's branch *)
  Lemma c2_site1 : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sl x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xa4))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    destruct (c2_refill x BK) as (_ & _ & ELF & ESL & EFL & _).
    pose proof (c2_y_regs inb x) as (YL & YS). rewrite ELF in YL. rewrite ESL in YS.
    rewrite ESL, ELF. pose proof MM as (_ & _ & _ & _ & MI & _).
    (* seqz a1,s1 ; slli a1,a1,2 ; mv a0,sp ; jal deflate *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? 1) ≪ 2) with (c2_fl x) by (rewrite EFL; reflexivity).
    refine (c2_call Q x m F fc (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xb4)%Z))) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB _ FRM _).
    { rewrite unsigned_lit by lia. reflexivity. }
    intros m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    set (y := compress2_body inb x) in *.
    destruct (KS m' fc' (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xb4)%Z))) t0' t1' t2' (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 BK' MM' FRM' RC) as [KOK KEX].
    rewrite YL, YS in KOK, KEX.
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    (* +0x90: beqz a0, +0xdc ; +0x94: j +0xe8 *)
    ret_pc_lits. zstep.
    rewrite (bv_eqb_lit0 (c2_err y)) by lia.
    destruct (Z.eqb_spec (c2_err y) 0) as [E|E].
    - cbv beta iota. exact (KOK E).
    - zstep. exact (KEX E).
  Qed.

  (** call site 2 (+0xc8: seqz a1,s1 ; slli ; mv a0,sp ; jal deflate, after the input refill), then +0xd8's branch *)
  Lemma c2_site2 : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_ai x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sl x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xec))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    destruct (c2_refill x BK) as (_ & _ & ELF & ESL & EFL & _).
    pose proof (c2_y_regs inb x) as (YL & YS). rewrite ELF in YL. rewrite ESL in YS.
    rewrite ESL, ELF. pose proof MM as (_ & _ & _ & _ & MI & _).
    (* seqz a1,s1 ; slli a1,a1,2 ; mv a0,sp ; jal deflate *)
    zstep. zstep. zstep. zstep.
    replace (Z.b2z (0 <? 1) ≪ 2) with (c2_fl x) by (rewrite EFL; reflexivity).
    refine (c2_call Q x m F fc (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xfc)%Z))) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a2 a3 a4 a5 a6 a7
              (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB _ FRM _).
    { rewrite unsigned_lit by lia. reflexivity. }
    intros m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
    set (y := compress2_body inb x) in *.
    destruct (KS m' fc' (Z_to_bv 64 (symaddr ((SymR2P.s_compress2_z + 0xfc)%Z))) t0' t1' t2' (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                 BK' MM' FRM' RC) as [KOK KEX].
    rewrite YL, YS in KOK, KEX.
    pose proof MM' as (_ & _ & _ & _ & MI' & _).
    (* +0xd8: bnez a0, +0xe8 *)
    ret_pc_lits. zstep.
    rewrite (bv_eqb_lit0 (c2_err y)) by lia.
    destruct (Z.eqb_spec (c2_err y) 0) as [E|E].
    - cbv beta iota. exact (KOK E).
    - cbv beta iota. exact (KEX E).
  Qed.

  (** the input refill (+0xb4: avail_in = min(sourceLen, MAX) ; sourceLen -= it), then call site 2 *)
  Lemma c2_rin : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_ao x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_avail_in x = 0 ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_lf x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xd8))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AI0 KS.
    pose proof BK as (B1 & B2 & B3 & B4 & _).
    destruct (c2_refill x BK) as (_ & _ & _ & ESL & _).
    assert (SLR : 0 <= c2_sourceLen x <= C2_MAX) by (pose proof H_INL; unfold C2_MAX; lia).
    assert (EAI : c2_ai x = c2_sourceLen x).
    { unfold c2_ai. rewrite AI0. change (0 =? 0) with true. cbv iota.
      destruct (C2_MAX <? c2_sourceLen x) eqn:LT; [apply Z.ltb_lt in LT; lia| reflexivity]. }
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s1 ; bltu s1,s2,+0xc0 *)
    zstep. zstep.
    rewrite (bv_ltu_lits (c2_sourceLen x) C2_MAX) by (unfold C2_MAX in *; lia).
    destruct (Z.ltb_spec (c2_sourceLen x) C2_MAX) as [LT|GE].
    - (* sw a0,8(sp) ; sub s1,s1,a0 *)
      cbv beta iota. zstep. zstep.
      replace (c2_sourceLen x + - c2_sourceLen x) with (c2_sl x) by (rewrite ESL; ring).
      rewrite <- EAI in CAI.
      pose proof (c2_mem_refill x _ _ (c2_ai x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      exact (c2_site2 Q x _ F fc ra gp tp t0 t1 t2 (Z_to_bv 64 (c2_sourceLen x)) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
    - (* sl = MAX: mv a0,s2 ; sw ; sub *)
      assert (E : c2_sourceLen x = C2_MAX) by lia.
      cbv beta iota. zstep. zstep. zstep.
      replace (c2_sourceLen x + - C2_MAX) with (c2_sl x) by (rewrite ESL, E; ring).
      rewrite <- E, <- EAI in CAI.
      pose proof (c2_mem_refill x _ _ (c2_ai x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      exact (c2_site2 Q x _ F fc ra gp tp t0 t1 t2 (Z_to_bv 64 C2_MAX) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
  Qed.

  (** the model's refill values when a cursor is non-zero / when the output cursor is empty *)
  Lemma c2_ao_nz : forall x, c2_avail_out x <> 0 -> c2_ao x = c2_avail_out x /\ c2_lf x = c2_left x.
  Proof. intros x H. unfold c2_ao, c2_lf. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma c2_ai_nz : forall x, c2_avail_in x <> 0 -> c2_ai x = c2_avail_in x /\ c2_sl x = c2_sourceLen x.
  Proof. intros x H. unfold c2_ai, c2_sl. apply Z.eqb_neq in H. rewrite H. split; reflexivity. Qed.

  Lemma c2_ao_z : forall x, c2_book x -> c2_avail_out x = 0 -> c2_ao x = c2_left x /\ c2_lf x = 0.
  Proof.
    intros x (_ & _ & _ & _ & B5 & B6 & B7 & _) H.
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    unfold c2_lf, c2_ao. rewrite H. change (0 =? 0) with true. cbv iota.
    destruct (C2_MAX <? c2_left x) eqn:LT; [apply Z.ltb_lt in LT; pose proof H_DL; unfold C2_MAX in LT; lia|].
    split; [reflexivity| ring].
  Qed.

  (** the output refill (+0x98: avail_out = min(left, MAX) ; left -= it), then +0xac's check of avail_in: call site 1, or
      the input refill *)
  Lemma c2_rout : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc -> c2_avail_out x = 0 ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xbc))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AO0 KS.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    destruct (c2_ao_z x BK AO0) as (EAO & ELF).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    assert (LR : 0 <= c2_left x <= C2_MAX) by (pose proof H_DL; unfold C2_MAX; lia).
    assert (AIR : 0 <= c2_avail_in x < 2^32) by (pose proof H_INL; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    pose proof (munch_refl [(SP + 8, SP + 12); (SP + 32, SP + 36)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    (* mv a0,s4 ; bltu s4,s2,+0xa4 *)
    zstep. zstep.
    rewrite (bv_ltu_lits (c2_left x) C2_MAX) by (unfold C2_MAX in *; lia).
    destruct (Z.ltb_spec (c2_left x) C2_MAX) as [LT|GE].
    - (* sw a0,32(sp) ; sub s4,s4,a0 ; lw a0,8(sp) ; bnez a0,+0x80 *)
      cbv beta iota. zstep. zstep.
      replace (c2_left x + - c2_left x) with (c2_lf x) by (rewrite ELF; ring).
      rewrite <- EAO in CAO.
      pose proof (c2_mem_refill x _ _ (c2_avail_in x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      zstep. zstep.
      rewrite (sx32_eqb0 (c2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (c2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota.
        exact (c2_rin Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM AI0 KS).
      + cbv beta iota. destruct (c2_ai_nz x AIN) as (EAI & ESL'). rewrite <- EAI in MM1. rewrite <- ESL'.
        exact (c2_site1 Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
    - (* left = MAX: mv a0,s2 first *)
      assert (E : c2_left x = C2_MAX) by lia.
      cbv beta iota. zstep. zstep. zstep.
      replace (c2_left x + - C2_MAX) with (c2_lf x) by (rewrite ELF, E; ring).
      rewrite <- E, <- EAO in CAO.
      pose proof (c2_mem_refill x _ _ (c2_avail_in x) (c2_ao x) m _ BK MM MU WM MI ST CAI CAO) as MM1.
      zstep. zstep.
      rewrite (sx32_eqb0 (c2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (c2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota.
        exact (c2_rin Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM AI0 KS).
      + cbv beta iota. destruct (c2_ai_nz x AIN) as (EAI & ESL'). rewrite <- EAI in MM1. rewrite <- ESL'.
        exact (c2_site1 Q x _ F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM1 WB FRM KS).
  Qed.

  (** one pass from the loop head (+0xdc: lw avail_out ; bnez ; +0x78: lw avail_in ; beqz): the refills the cursors need,
      then call site 1 or 2 *)
  Lemma c2_pass : forall (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> ZArmsD.dslp_window_bad (c2_s x) = false -> frm0 fc ->
    c2_K Q (compress2_body inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x100))) fc None m (seg_rom psegs)).
  Proof.
    intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS.
    pose proof BK as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & _).
    assert (ZO : 0 <= zlength (c2_out x)) by (clear; unfold zlength; lia).
    assert (AOR : 0 <= c2_avail_out x < 2^32) by (pose proof H_DL; lia).
    assert (AIR : 0 <= c2_avail_in x < 2^32) by (pose proof H_INL; lia).
    pose proof MM as (_ & (CNI & CAI & CNO & CAO) & _ & _ & MI & ST & _).
    (* lw a0,32(sp) ; bnez a0,+0x78 *)
    zstep. zstep.
    rewrite (sx32_eqb0 (c2_avail_out x)) by exact AOR.
    destruct (Z.eqb_spec (c2_avail_out x) 0) as [AO0|AON].
    - (* +0xe4: j +0x98 *)
      cbv beta iota delta [negb]. zstep.
      exact (c2_rout Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_out x))) a1 a2 a3 a4 a5 a6 a7
                     s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AO0 KS).
    - cbv beta iota delta [negb]. destruct (c2_ao_nz x AON) as (EAO & ELF).
      (* +0x78: lw a0,8(sp) ; beqz a0,+0xb4 *)
      zstep. zstep.
      rewrite (sx32_eqb0 (c2_avail_in x)) by exact AIR.
      destruct (Z.eqb_spec (c2_avail_in x) 0) as [AI0|AIN].
      + cbv beta iota. rewrite <- EAO in MM. rewrite <- ELF.
        exact (c2_rin Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM AI0 KS).
      + cbv beta iota. destruct (c2_ai_nz x AIN) as (EAI & ESL).
        rewrite <- EAO, <- EAI in MM. rewrite <- ELF, <- ESL.
        exact (c2_site1 Q x m F fc ra gp tp t0 t1 t2 (sx32 (Z_to_bv 64 (c2_avail_in x))) a1 a2 a3 a4 a5 a6 a7
                        s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM WB FRM KS).
  Qed.

  (** the loop's exit (+0xe8, a0 = the code) for the final state *)
  Definition c2_X (Q : machine_state -> Prop) (y : c2st) (F : bvmap 5 word) (gp tp s5 s6 s7 s8 s9 s10 s11 : word) : Prop :=
    forall (m' : mem) (fc' : bv 32) (ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      c2_book y -> c2_mem y (c2_avail_in y) (c2_avail_out y) m' -> frm0 fc' -> -2^31 <= c2_err y < 2^31 -> c2_err y <> Z_OK ->
      evt psegs Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 dlc) (Z_to_bv 64 dst)
                           (Z_to_bv 64 (c2_err y)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 (c2_sourceLen y))
                           (Z_to_bv 64 (c2_left y)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x10c))) fc' None m' (seg_rom psegs)).

  (** progress: a pass that returns Z_OK consumed input or produced output, under ZLogCompress's loop invariant CI
      (c2_body_prog; the bookkeeping makes every pass a Z_FINISH one) *)
  Lemma C2_PROG : forall x ai ao (m : mem), ZLogCompress.CI B dl x -> c2_book x -> c2_mem x ai ao m ->
    c2_err (compress2_body inb x) = Z_OK -> c2M (compress2_body inb x) < c2M x.
  Proof.
    intros x ai ao m CI BK _ EOK. destruct (c2_refill x BK) as (_ & _ & _ & ESL & _).
    exact (c2_body_prog inb B dl x H_INB CI ESL EOK).
  Qed.

  (** the window invariant across a deflate call (HW_PRES,                             ): HWL, kept by deflate_m *)
  Lemma c2_body_hwl : forall x, ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x ->
    DeflateDeqCore.HWL (c2_s (compress2_body inb x)).
  Proof.
    intros x C HW BK. pose proof C as [Hdwf HDI Hlbs Had Hz Hleft Hao Hai Hsl Hpos Hout Hblks Hlen0 Htot Hrc0].
    destruct (c2_refill x BK) as (_ & _ & _ & ESL & EFL & _).
    assert (AO : 0 <= c2_ao x < 2^32).
    { unfold c2_ao, C2_MAX. destruct (Z.eqb_spec (c2_avail_out x) 0); [destruct (Z.ltb_spec 4294967295 (c2_left x)) |]; lia. }
    assert (AI : 0 <= c2_ai x < 2^32).
    { unfold c2_ai, C2_MAX. destruct (Z.eqb_spec (c2_avail_in x) 0); [destruct (Z.ltb_spec 4294967295 (c2_sourceLen x)) |]; lia. }
    assert (Hzc : RefDeflateRel.zcall_ok (c2_zc inb x)).
    { unfold RefDeflateRel.zcall_ok, c2_zc. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|]. split; [exact AO|].
      split; [pose proof (ZLogCompress.zlength_zfirstn_le (c2_ai x) (zskipn (c2_in_pos x) inb) ltac:(lia)); lia|].
      apply ZLogCompress.bytes_zfirstn_zskipn. exact H_INB. }
    assert (Hdok : RefDeflateRel.DOK (c2_s x) (c2_zc inb x) (c2_fl x)).
    { unfold RefDeflateRel.DOK, RefDeflateRel.DADLER, c2_zc. cbn [zc_strm].
      split; [exact Hdwf|]. split; [exact Hzc|]. split; [rewrite EFL; unfold Z_FINISH; lia|]. split; [exact Had| exact HDI]. }
    pose proof (ZcHwlU.HWL_pres_deflate_m (c2_s x) (c2_zc inb x) (c2_fl x) Hlbs Hdok HW) as H1.
    rewrite c2_body_eq. destruct (deflate_m (c2_s x) (c2_zc inb x) (c2_fl x)) as [s1 r]. exact H1.
  Qed.

  Lemma c2_loop_step : forall n source x, compress2_loop (S n) source x =
    if c2_err (compress2_body source x) =? Z_OK then compress2_loop n source (compress2_body source x) else compress2_body source x.
  Proof. reflexivity. Qed.

  (** the loop from its head, with fuel above the measure: it reaches the exit with the model's final state *)
  Lemma c2_loop : forall (n : nat) (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2M x < Z.of_nat n -> ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> frm0 fc ->
    c2_X Q (compress2_loop n inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0x100))) fc None m (seg_rom psegs)).
  Proof.
    induction n as [|n IH];
      intros Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HM CI HW BK MM FRM KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold c2M in HM. lia.
    - apply (c2_pass Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM (window_good _ (ZLogCompress.ci_DI _ _ _ CI) (hw_ok_of_HWL _ HW)) FRM).
      intros m' fc' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
      rewrite c2_loop_step in KX. split.
      + intros EOK. replace (c2_err (compress2_body inb x) =? Z_OK) with true in KX by (symmetry; apply Z.eqb_eq; exact EOK).
        apply (IH Q (compress2_body inb x) m' F fc' ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                  s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6');
          [| exact (ZLogCompress.c2_body_CI inb B dl H_INB x CI)| exact (c2_body_hwl x CI HW BK)| exact BK'| exact MM'| exact FRM'| exact KX].
        pose proof (C2_PROG x _ _ m CI BK MM EOK). lia.
      + intros ENOK. replace (c2_err (compress2_body inb x) =? Z_OK) with false in KX by (symmetry; apply Z.eqb_neq; exact ENOK).
        exact (KX m' fc' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC ENOK).
  Qed.

  (** the loop as compress2 enters it: at the output refill (+0x98), the output cursor empty *)
  Lemma c2_loop0 : forall (n : nat) (Q : machine_state -> Prop) (x : c2st) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    c2M x < Z.of_nat n -> ZLogCompress.CI B dl x -> DeflateDeqCore.HWL (c2_s x) -> c2_book x -> c2_mem x (c2_avail_in x) (c2_avail_out x) m -> frm0 fc ->
    c2_avail_out x = 0 ->
    c2_X Q (compress2_loop n inb x) F gp tp s5 s6 s7 s8 s9 s10 s11 ->
    evt psegs Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 (Z_to_bv 64 dlc) (Z_to_bv 64 dst) a0 a1 a2 a3 a4 a5 a6 a7
                         (Z_to_bv 64 (c2_sourceLen x)) (Z_to_bv 64 (c2_left x)) (Z_to_bv 64 C2_MAX) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 (addr! (AddrP.f_compress2_z + 0xbc))) fc None m (seg_rom psegs)).
  Proof.
    intros [|n] Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 HM CI HW BK MM FRM AO0 KX.
    - exfalso. pose proof BK as (_ & B2 & B3 & _ & B5 & B6 & _). unfold c2M in HM. lia.
    - apply (c2_rout Q x m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 BK MM (window_good _ (ZLogCompress.ci_DI _ _ _ CI) (hw_ok_of_HWL _ HW)) FRM AO0).
      intros m' fc' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC.
      rewrite c2_loop_step in KX. split.
      + intros EOK. replace (c2_err (compress2_body inb x) =? Z_OK) with true in KX by (symmetry; apply Z.eqb_eq; exact EOK).
        apply (c2_loop n Q (compress2_body inb x) m' F fc' ra' gp tp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7'
                  s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6');
          [| exact (ZLogCompress.c2_body_CI inb B dl H_INB x CI)| exact (c2_body_hwl x CI HW BK)| exact BK'| exact MM'| exact FRM'| exact KX].
        pose proof (C2_PROG x _ _ m CI BK MM EOK). lia.
      + intros ENOK. replace (c2_err (compress2_body inb x) =? Z_OK) with false in KX by (symmetry; apply Z.eqb_neq; exact ENOK).
        exact (KX m' fc' ra' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' BK' MM' FRM' RC ENOK).
  Qed.
End C2.
