(*         (ZD2_U, deflateSetDictionary,           ): the pieces ZdSetDictU6.sd_twin composes: the stream's cells and
   srep_at across adler32's write and its stack (zsrep_adler2, srep_zs2); the binary's adler32 is the model's on a
   canonical adler (adler_eq, from InflAdlerCk / InflAdlerExact); sdr_post as the statement's zd_ret; the model's tail
   (       's ZdDeqDictU4 sd_fin1 / sd_fin2) from sdf (fin_srep); and sd_succ, + 0x100 to the return as the model's
   sd_mainp after sd_pre. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz FillWinModel Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require AdlerModel InflAdlerCk InflAdlerExact.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require CkLibDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u FillWin6uA SetDict6uD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import SetDict6uM SetDict6uN.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdUpdU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdFrameU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdParamsU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDictU4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictRawU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictSrU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdSetDictU4.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation sdf := SetDict6uD.sdf.

Local Ltac sdh_disj :=
  repeat match goal with H : ?A \/ ?B |- _ => change (ZdSetDictU4.sdh (A \/ B)) in H end.

(* ===================================================================== *)
(** ** the stream's cells across a write inside it and one apart from the state *)

Lemma zsrep_adler2 : forall (m m' : mem) pv S z ad a b,
  zsrep m pv S z -> munch [(pv + 96, pv + 96 + 8); (a, b)] m m' -> wmono psegs m m' -> (pv + 112 <= a \/ b <= pv) ->
  rw_cells psegs m' (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2^64 ->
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
  ZdRepU.srep_at m L HA pv z X S p gh -> munch [(lo, hi); (a, b)] m m' -> wmono psegs m m' -> pv <= lo -> hi <= pv + 112 ->
  (S + DS6u.ds6u_SIZE <= a \/ b <= S) ->
  (DSLayout.p_window p + arr_len (ds_window X) <= a \/ b <= DSLayout.p_window p) ->
  (DSLayout.p_prev p + 2 * arr_len (ds_prev X) <= a \/ b <= DSLayout.p_prev p) ->
  (DSLayout.p_head p + 2 * arr_len (ds_head X) <= a \/ b <= DSLayout.p_head p) ->
  (DSLayout.p_pending_buf p + arr_len (ds_pending_buf X) <= a \/ b <= DSLayout.p_pending_buf p) ->
  zsrep m' pv S z' -> ZdRepU.srep_at m' L HA pv z' X S p gh.
Proof.
  intros m m' L HA pv z z' X S p gh lo hi a b SAt MU WM L1 L2 DS DW DP DH DB ZS'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (ZdUpdU.dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold ZdRepU.srep_at, ZdRepU.srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply ZdUpdU.fields_munch; [exact SC | exact DS6u.ds6u_layout_within | exact MU
                               | cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; split; [clear - A_zs L1 L2; lia | split; [clear - DS; lia | exact I]]
                               | clear - S0; lia | unfold DS6u.ds6u_SIZE; clear - SH; lia]|].
  split; [eapply ZdFrameU.ds6u_arrays_munch; [exact AR | exact MU
                                    | cbn [disjoint_from]; split; [clear - A_zs L1 L2; lia | split; [clear - DS; lia | exact I]]
                                    | clear - S0; lia | clear - SH; lia]|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZs|]. split; [exact DB8|].
  split; [eapply ZdFrameU.arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from];
                                       split; [clear - A_zw L1 L2; lia | split; [clear - DW; lia | exact I]]
                            | clear - IW; lia | right; clear - IW WU; lia | reflexivity]|].
  split; [eapply ZdFrameU.arr_munch; [exact PA | exact MU | cbn [disjoint_from];
                                       split; [clear - A_zp L1 L2; lia | split; [clear - DP; lia | exact I]]
                            | clear - IP; lia | right; clear - IP PU; lia | reflexivity]|].
  split; [eapply ZdFrameU.arr_munch; [exact HD | exact MU | cbn [disjoint_from];
                                       split; [clear - A_zh L1 L2; lia | split; [clear - DH; lia | exact I]]
                            | clear - IH; lia | right; clear - IH HU; lia | reflexivity]|].
  split; [eapply ZdFrameU.arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from];
                                       split; [clear - A_zb L1 L2; lia | split; [clear - DB; lia | exact I]]
                            | clear - IB; lia | right; clear - IB BU; lia | reflexivity]|].
  split; [exact BLK|].
  split; [unfold ZdRepU.dsk_wr in *; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  exact (conj APt DIv).
Qed.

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
(** ** posts *)

Lemma sdr_to_zd : forall F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W W' (m : mem) (P P' : mem -> Prop) ms,
  ZdSetDictRawU.sdr_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo v W' m P ms ->
  frm0 fc -> -2^31 <= v < 2^31 -> sub_fp ((bv_unsigned sp + -80, bv_unsigned sp) :: W') (W ++ [(lo, bv_unsigned sp)]) ->
  (forall m', P m' -> P' m') ->
  ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo W m v P' ms.
Proof.
  intros until ms.
  intros (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI & ST & HP)
    FRM VR SB HPP.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc, m'.
  split; [exact E|]. split; [exact FRM|]. split; [exact VR|].
  split; [eapply munch_weaken; [exact SB | exact MU]|].
  split; [exact WM|]. split; [exact MI|]. split; [exact ST | exact (HPP _ HP)].
Qed.

(** zlib 1.4's frame (80 bytes) inside the statement's [lo, sp): ZdParamsU.frame_sub for it *)
Lemma frame_sub80 : forall W lo (sp : word), lo + 80 <= bv_unsigned sp ->
  sub_fp [(bv_unsigned sp + -80, bv_unsigned sp)] (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. apply ZdParamsU.outside_app_r in Hx. cbn [outside] in Hx |- *. destruct Hx as (Hx & _).
  split; [lia | exact I].
Qed.

Lemma sub_ret : forall W lo (sp : word), lo + 80 <= bv_unsigned sp ->
  sub_fp ((bv_unsigned sp + -80, bv_unsigned sp) :: (W ++ [(lo, bv_unsigned sp + -80)])) (W ++ [(lo, bv_unsigned sp)]).
Proof.
  intros W lo sp H x Hx. pose proof (ZdParamsU.outside_app_l _ _ _ Hx) as H1. apply ZdParamsU.outside_app_r in Hx.
  cbn [outside] in Hx |- *. destruct Hx as (Hx & _). split; [lia|].
  apply ZdParamsU.outside_app_join; [exact H1|]. cbn [outside]. split; [lia | exact I].
Qed.

(** the model's tail as sdf with the stream's cursors put back, on a destructed state (flat records) *)
Lemma fin_eq : forall Y st w,
  ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w
  = set_strm (set_gzhead (sdf Y w) (ds_gzhead Y)) (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)).
Proof. intros Y st w. vm_compute. reflexivity. Qed.

Lemma fin_zs : forall Y st w,
  zstrm_of_cs (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)) = zstrm_of_cs (ds_strm Y).
Proof. intros Y st w. vm_compute. reflexivity. Qed.

(** the model's tail (       's sd_fin1 / sd_fin2) from sd_from_100's post: the stream's cursors put back do not matter
    to srep_at, the gzhead id is the state's (kz) *)
Lemma fin_srep : forall (m : mem) L HA pv S p gh (Y c1 : deflate_state) w st,
  kz Y = kz c1 ->
  ZdRepU.srep_at m L HA pv (zstrm_of_cs (ds_strm Y)) (set_gzhead (sdf Y w) (ds_gzhead c1)) S p gh ->
  ZdRepU.srep_at m L HA pv (zstrm_of_cs (ds_strm (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w)))
                 (ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 Y) st w) S p gh.
Proof.
  intros m L HA pv S p gh Y c1 w st KZ H.
  assert (EG : ds_gzhead c1 = ds_gzhead Y) by exact (eq_sym (f_equal ds_gzhead KZ)).
  rewrite EG in H. rewrite fin_zs, fin_eq.
  exact (ZdUpdU.srep_at_set_strm _ _ _ _ _ _ _ _ _ _ H).
Qed.

Lemma strm_cut : forall s w (d : list Z), ds_strm (fst (ZdDeqDictU4.sd_cut s w d)) = ds_strm s.
Proof.
  intros s w d. unfold ZdDeqDictU4.sd_cut.
  destruct (ds_w_size s <=? zlength d); [destruct (w =? 0)|]; reflexivity.
Qed.

Section Env.
Context {rc : runConstT}.

(** + 0x130 (zlib 1.4; + 0x100 at 1.3.1) to the return, as the model's tail of sd_mainp after sd_pre, for the stream
    [z1] the memory holds *)
Lemma sd_succ : forall (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) L HA pv z1 X S p gh (d : list Z) dp lo
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' t0 t1 t2 s1x a0x a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 : word) (j : list byte) (w : Z),
  ZdRepU.srep_at m L HA pv z1 X S p gh ->
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -80) -> lo + 608 <= bv_unsigned sp -> ATOP <= lo -> frm0 fc ->
  rw_cells psegs m (bv_unsigned sp + -80) (ZdSetDictRawU.sd_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  munch ((bv_unsigned sp + -80, bv_unsigned sp) :: (ZdStmt2DU.strm_ivls L pv X ++ [(lo, bv_unsigned sp + -80)])) m0 m ->
  wmono psegs m0 m ->
  ZdStmt2DU.stk_apart L pv X lo sp ->
  (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
  0 < dp -> dp + zlength d <= lo ->
  (forall a, dp - 1 <= a < dp + zlength d -> ~ LibRepP.fp_strm pv a /\ ~ LibRepP.fp_blks L (LibInvD.def_blks X) a) ->
  bv_unsigned sp <= 2^63 -> pv + 112 <= 2^63 ->
  bytes_at psegs m dp (Stdio.to_bytes d) -> Forall (fun x => 0 <= x < 256) d -> zlength d < 2^32 ->
  ds_wrap X = w -> ds_lookahead X = 0 ->
  (forall i, 0 <= i < ds_w_size X -> 0 <= arr_get (ds_prev X) i < 65536) ->
  (forall i, 0 <= i < ds_hash_size X -> 0 <= arr_get (ds_head X) i < 65536) ->
  ds_block_start X <= ds_strstart X -> ds_strstart X - ds_block_start X <= 2 ^ 61 ->
  let c := ZdDeqDictU4.sd_cut (set_wrap (set_strm X (cstrm_of_call (mkZCall [] 0 z1))) 0) w d in
  let Fx := ZdDeqDictU4.sd_fin2 (ZdDeqDictU4.sd_fin1 (setdict_outer (Z.to_nat (zlength (snd c) + 2))
              (fill_window (ZdDeqDictU4.sd_load (fst c) (snd c))))) (ds_strm (fst c)) w in
  evt psegs
    (fun ms' => ZdStmt2DU.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DU.strm_ivls L pv X) m0 0
                  (fun m' => ZdRepU.srep_at m' L HA pv (zstrm_of_cs (ds_strm Fx)) Fx S p gh) ms')
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 S) s1x a0x (Z_to_bv 64 dp)
             (Z_to_bv 64 (zlength d)) (Z_to_bv 64 pv) a4 a5 a6 a7 s2x (Z_to_bv 64 w) (Z_to_bv 64 pv) s5x s6x
             s7x s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrU.f_deflateSetDictionary + 0x130))) fc None m (seg_rom psegs)).
Proof.
  intros F fc m0 m L HA pv z1 X S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         ra' t0 t1 t2 s1x a0x a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j w
         SA MI ST SPL ATL FRM FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB BSS BSR.
  cbv zeta.
  set (X0 := set_strm X (cstrm_of_call (mkZCall [] 0 z1))).
  set (c := ZdDeqDictU4.sd_cut (set_wrap X0 0) w d).
  assert (ESC : ds_strm (fst c) = cstrm_of_call (mkZCall [] 0 z1)) by (unfold c; rewrite strm_cut; reflexivity).
  assert (EL : ZdDeqDictU4.sd_load (fst c) (snd c) = set_strm (fst c) (cstrm_of_call (mkZCall (snd c) 0 z1))).
  { unfold ZdDeqDictU4.sd_load. rewrite ESC. reflexivity. }
  rewrite EL.
  eapply evt_mono.
  { exact (ZdSetDictU4.sd_from_100 F fc m0 m L HA pv z1 X0 S p gh d dp lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             ra' t0 t1 t2 s1x a0x a4 a5 a6 a7 s2x s5x s6x s7x t3 t4 t5 t6 j w (ZdUpdU.srep_at_set_strm _ _ _ _ _ _ _ _ _ _ SA)
             MI ST SPL ATL FR MU0 WM0 SAP PVI DP0 DPL DFP SP63 PV63 BI DB DL EW L0 PB HB BSS BSR). }
  intros ms' H. eapply sdr_to_zd; [exact H | exact FRM | lia | apply sub_ret; lia |].
  intros m' HP. apply (fin_srep m' L HA pv S p gh _ (fst c)); [| exact HP].
  rewrite kz_outer, kz_fill_window, kz_set_strm. reflexivity.
Qed.

End Env.
