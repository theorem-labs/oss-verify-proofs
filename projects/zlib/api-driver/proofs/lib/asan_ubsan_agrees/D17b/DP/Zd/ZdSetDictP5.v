(*         (ZD2_P, deflateSetDictionary,           ): the P twin of                  , the pieces ZdSetDictP6.sd_twin
   composes: the binary's adler32 is the model's on a canonical adler (adler_eq, from InflAdlerCk / InflAdlerExact);
   sdr_post as the statement's zd_ret; the model's tail (       's ZdDeqDictU4 sd_fin1 / sd_fin2) from sdf (fin_srep);
   and the two success paths to the return as the model's sd_mainp after sd_pre: sd_succ0 from + 0x114 (wrap <> 1) and
   sd_succ1 from + 0xe4 (wrap = 1, adler32's result in a3). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel InflAdlerCk InflAdlerExact.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require SetDict6pD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. (*    , multi-statement line missed by r39rewrite (             ): was D17b.DslSpec *) From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdUpdP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdParamsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdSetDictP4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p ZdFrameP.   (* zlib 1.4: srep_zs2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
Import ListNotations.
(*      (             ): qualified LibRepP.x written D17b.DP.Tr2.LibRepP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation sdf := SetDict6pD.sdf.

(* ===================================================================== *)
(** ** the model's adler32 is the binary's on a canonical adler *)

Lemma unsigned_to_bytes : forall (d : list Z), Forall (fun x => 0 <= x < 256) d -> map bv_unsigned (Stdio.to_bytes d) = d.
Proof.
  induction d as [|x d IH]; intros H; [reflexivity|].
  apply Forall_cons_iff in H as [Hx Hd]. unfold Stdio.to_bytes in *. cbn [map].
  rewrite (IH Hd). f_equal. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hx.
Qed.

Lemma adler_eq : forall a (d : list Z), AdlerModel.adler_canon a -> Forall (fun x => 0 <= x < 256) d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks.CkModel.adler32_z_model a (map bv_unsigned (Stdio.to_bytes d)) = adler32_upd a d.
Proof.
  intros a d C B. rewrite (unsigned_to_bytes d B).
  rewrite (InflAdlerCk.adler32_z_model_exact a d); [| destruct C as (C0 & _); lia | exact B].
  unfold adler32_upd. exact (InflAdlerExact.iadler32_upd_canon a d C B).
Qed.

(* ===================================================================== *)
(** ** zlib 1.4 (                 ): the stream's cells and srep_at across adler32's write and its stack. 1.4's P code
    stores strm->adler inside ZdSetDictRawP.sd_adler, whose write set is the adler cell and adler32's 32 stack bytes;
    these are the P twins of ZdSetDictU5.zsrep_adler2 / srep_zs2. *)

Lemma zsrep_adler2 : forall (m m' : mem) pv S z ad a b,
  zsrep m pv S z -> munch [(pv + 96, pv + 96 + 8); (a, b)] m m' -> wmono psegs m m' -> (pv + 112 <= a \/ b <= pv) ->
  rw_cells psegs m' (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2^64 ->
  zsrep m' pv S (zs_set_adler ad z).
Proof.
  intros m m' pv S z ad a b ZS MU WM D AD ADR.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & EMA & CMS) & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  unfold zsrep, zsrep_hz. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg zs_set_adler].
  split; [eapply rw_cells_transport; [exact CST | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZA | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZF | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact COP | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTI | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTO | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CDT | exact MU | exact WM | cbn; lia]|].
  split; [exact AD|].
  split; [exists ma0; split; [exact EMA | eapply rw_cells_transport; [exact CMS | exact MU | exact WM | cbn; lia]]|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [eapply rw_cells_transport; [exact CNI | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAI | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CNO | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAO | exact MU | exact WM | cbn; lia]|].
    eapply rw_cells_transport; [exact CRS | exact MU | exact WM | cbn; lia]. }
  exact (conj R1 (conj R2 (conj ADR (conj R4 (conj PV0 (conj PV8 PVH)))))).
Qed.

Lemma srep_zs2 : forall (m m' : mem) L HA pv z z' X S p gh lo hi a b,
  ZdRepP.srep_at m L HA pv z X S p gh -> munch [(lo, hi); (a, b)] m m' -> wmono psegs m m' -> pv <= lo -> hi <= pv + 112 ->
  (S + DS6p.ds6p_SIZE <= a \/ b <= S) ->
  (DSLayout.p_window p + arr_len (ds_window X) <= a \/ b <= DSLayout.p_window p) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev X) <= a \/ b <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head X) <= a \/ b <= DSLayout.p_head p) ->
  (DSLayout.p_pending_buf p + arr_len (ds_pending_buf X) <= a \/ b <= DSLayout.p_pending_buf p) ->
  zsrep m' pv S z' -> ZdRepP.srep_at m' L HA pv z' X S p gh.
Proof.
  intros m m' L HA pv z z' X S p gh lo hi a b SAt MU WM L1 L2 DS DW DP DH DB ZS'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (ZdUpdP.dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6p.ds6p_SIZE in *.
  unfold ZdRepP.srep_at, ZdRepP.srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply ZdUpdP.fields_munch; [exact SC | exact DS6p.ds6p_layout_within | exact MU
                               | cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; split; [clear - A_zs L1 L2; lia | split; [clear - DS; lia | exact I]]
                               | clear - S0; lia | unfold DS6p.ds6p_SIZE; clear - SH; lia]|].
  split; [eapply ZdFrameP.ds6u_arrays_munch; [exact AR | exact MU
                                    | cbn [disjoint_from]; split; [clear - A_zs L1 L2; lia | split; [clear - DS; lia | exact I]]
                                    | clear - S0; lia | clear - SH; lia]|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZs|]. split; [exact DB8|].
  split; [eapply ZdFrameP.arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from];
                                       split; [clear - A_zw L1 L2; lia | split; [clear - DW; lia | exact I]]
                            | clear - IW; lia | right; clear - IW WU; lia | reflexivity]|].
  split; [eapply ZdFrameP.arr_munch; [exact PA | exact MU | cbn [disjoint_from];
                                       split; [clear - A_zp L1 L2; lia | split; [clear - DP; lia | exact I]]
                            | clear - IP; lia | right; clear - IP PU; lia | reflexivity]|].
  split; [eapply ZdFrameP.arr_munch; [exact HD | exact MU | cbn [disjoint_from];
                                       split; [clear - A_zh L1 L2; lia | split; [clear - DH; lia | exact I]]
                            | clear - IH; lia | right; clear - IH HU; lia | reflexivity]|].
  split; [eapply ZdFrameP.arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from];
                                       split; [clear - A_zb L1 L2; lia | split; [clear - DB; lia | exact I]]
                            | clear - IB; lia | right; clear - IB BU; lia | reflexivity]|].
  split; [exact BLK|].
  split; [unfold ZdRepP.dsk_wr in *; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  exact (conj APt DIv).
Qed.

(* ===================================================================== *)
(** ** posts *)

Lemma sdr_to_zd : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W W' (m : mem) (P P' : mem -> Prop) ms,
  ZdSetDictRawP.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W' m P ms ->
  frm0 fc -> -2^31 <= v < 2^31 -> sub_fp ((bv_unsigned sp + -64, bv_unsigned sp) :: W') (W ++ [(lo, bv_unsigned sp)]) ->
  (forall m', P m' -> P' m') ->
  ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m v P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP)
    FRM VR SB HPP.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
  split; [exact E|]. split; [exact FRM|]. split; [exact VR|].
  split; [eapply munch_weaken; [exact SB | exact MU]|].
  split; [exact WM|]. split; [exact MI|]. split; [exact ST | exact (HPP _ HP)].
Qed.

Lemma sub_ret : forall W lo (sp : word), lo + 64 <= bv_unsigned sp ->
  sub_fp ((bv_unsigned sp + -64, bv_unsigned sp) :: (W ++ [(lo, bv_unsigned sp + -64)])) (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. pose proof (ZdParamsP.outside_app_l _ _ _ Hx) as H1. apply ZdParamsP.outside_app_r in Hx.
  cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [lia|].
  apply ZdParamsP.outside_app_join; [exact H1|]. cbn [outside]. split; [lia | exact I].
Qed.

(** the model's tail as sdf with the stream's cursors put back, on abstract states (vm_compute: setter chains) *)
Lemma fin_eq : forall Y st w,
  ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w
  = set_strm (set_gzhead (sdf Y w) (ds_gzhead Y)) (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)).
Proof. intros Y st w. vm_compute. reflexivity. Qed.

Lemma fin_zs : forall Y st w,
  zstrm_of_cs (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)) = zstrm_of_cs (ds_strm Y).
Proof. intros Y st w. vm_compute. reflexivity. Qed.

(** the model's tail (       's sd_fin1 / sd_fin2) from ZdSetDictP4's posts: the stream's cursors put back do not matter
    to srep_at, the gzhead id is the state's (kz) *)
Lemma fin_srep : forall (m : mem) L HA pv S p gh (Y c1 : deflate_state) w st,
  kz Y = kz c1 ->
  ZdRepP.srep_at m L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead c1)) S p gh ->
  ZdRepP.srep_at m L HA pv (zstrm_of_cs (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)))
                 (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w) S p gh.
Proof.
  intros m L HA pv S p gh Y c1 w st KZ H.
  assert (EG : ds_gzhead c1 = ds_gzhead Y) by exact (eq_sym (f_equal ds_gzhead KZ)).
  rewrite EG in H. rewrite fin_zs, fin_eq.
  exact (ZdUpdP.srep_at_set_strm _ _ _ _ _ _ _ _ _ _ H).
Qed.

Lemma strm_cut : forall s w (d : list Z), ds_strm (fst (ZdDeqDictU4.sd_cut s w d)) = ds_strm s.
Proof.
  intros s w d. unfold ZdDeqDictU4.sd_cut.
  destruct (ds_w_size s <=? zlength d); [destruct (w =? 0)|]; reflexivity.
Qed.

Section Env.
Context {rc : runConstT}.

(** zlib 1.4's P code: + 0x120 serves every wrap <> 0 (wrap = 1 comes there from adler32 with strm->adler stored:
    ZdSetDictRawP.sd_adler), + 0x24c serves wrap = 0. sd_succn / sd_succz replace 1.3.1's sd_succ0 / sd_succ1. *)

(** + 0x120 (wrap <> 0) to the return, as the model's tail of sd_mainp after sd_pre, for the stream [z1] the memory
    holds *)
Lemma sd_succn : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word) (w : Z),
  ZdRepP.srep_at m L HA pv z1 X S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo -> frm0 fc ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X = w -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  w <> 0 ->
  let c := ZdDeqDictU4.sd_cut (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) w d in
  let Fx := ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 (setdict_outer (Z.to_nat (zlength (snd c) + 2))
              (fill_window (ZdDeqDictU4.sd_load (fst c) (snd c))))) (ds_strm (fst c)) w in
  evt psegs
    (fun ms' => ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv X) m0 0
                  (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Fx)) Fx S p gh) ms')
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x120))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 w
         SA MI ST SPL ATL FRM FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB W0n.
  cbv zeta.
  set (X0 := set_strm X (cstrm_of_call (mkZCall [] 0 z1))).
  set (c := ZdDeqDictU4.sd_cut (set_wrap X0 0) w d).
  assert (ESC : ds_strm (fst c) = cstrm_of_call (mkZCall [] 0 z1)) by (unfold c; rewrite strm_cut; reflexivity).
  assert (EL : ZdDeqDictU4.sd_load (fst c) (snd c) = set_strm (fst c) (cstrm_of_call (mkZCall (snd c) 0 z1))).
  { unfold ZdDeqDictU4.sd_load. rewrite ESC. reflexivity. }
  rewrite EL.
  eapply evt_mono.
  { exact (ZdSetDictP4.sd_from_120 F fc m0 m L HA pv z1 X0 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 w (ZdUpdP.srep_at_set_strm _ _ _ _ _ _ _ _ _ _ SA)
             MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB W0n). }
  intros ms' H. eapply sdr_to_zd; [exact H | exact FRM | lia | apply sub_ret; lia |].
  intros m' HP. apply (fin_srep m' L HA pv S p gh _ (fst c)); [| exact HP].
  rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity.
Qed.

(** + 0x24c (wrap = 0, block_start = strstart) to the return, the same for wrap 0 *)
Lemma sd_succz : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 : word),
  ZdRepP.srep_at m L HA pv z1 X S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -64) -> lo + 592 <= bv_unsigned sp -> ATOP <= lo -> frm0 fc ->
  rw_cells psegs m (bv_unsigned sp + -64) (ZdSetDictRawP.sd_frame ra s0 s1 s2 s3 s4 s5 s6) ->
  munch ((bv_unsigned sp + -64, bv_unsigned sp) :: (ZdStmt2DP.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -64)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DP.stk_apart L pv X lo sp ->
  (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ D17b.DP.Tr2.LibRepP.fp_strm pv a /\ ~ D17b.DP.Tr2.LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X = 0 -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  let c := ZdDeqDictU4.sd_cut (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) 0 d in
  let Fx := ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 (setdict_outer (Z.to_nat (zlength (snd c) + 2))
              (fill_window (ZdDeqDictU4.sd_load (fst c) (snd c))))) (ds_strm (fst c)) 0 in
  evt psegs
    (fun ms' => ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv X) m0 0
                  (fun m' => ZdRepP.srep_at m' L HA pv (zstrm_of_cs (ds_strm Fx)) Fx S p gh) ms')
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x (Z_to_bv 64 pv) (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7 s2x (Z_to_bv 64 0) (Z_to_bv 64 (S + 5932)) s5x s6x s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateSetDictionary + 0x24c))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6
         SA MI ST SPL ATL FRM FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB.
  cbv zeta.
  set (X0 := set_strm X (cstrm_of_call (mkZCall [] 0 z1))).
  set (c := ZdDeqDictU4.sd_cut (set_wrap X0 0) 0 d).
  assert (ESC : ds_strm (fst c) = cstrm_of_call (mkZCall [] 0 z1)) by (unfold c; rewrite strm_cut; reflexivity).
  assert (EL : ZdDeqDictU4.sd_load (fst c) (snd c) = set_strm (fst c) (cstrm_of_call (mkZCall (snd c) 0 z1))).
  { unfold ZdDeqDictU4.sd_load. rewrite ESC. reflexivity. }
  rewrite EL.
  eapply evt_mono.
  { exact (ZdSetDictP4.sd_from_24c F fc m0 m L HA pv z1 X0 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra' t0 t1 t2 s1x a3 a4 a5 a6 a7 s2x s5x s6x t3 t4 t5 t6 (ZdUpdP.srep_at_set_strm _ _ _ _ _ _ _ _ _ _ SA)
             MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB). }
  intros ms' H. eapply sdr_to_zd; [exact H | exact FRM | lia | apply sub_ret; lia |].
  intros m' HP. apply (fin_srep m' L HA pv S p gh _ (fst c)); [| exact HP].
  rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity.
Qed.


End Env.
