(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                     , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D E15 M5, E7g P side,           ): ZdDeflPostZcP.srep_at_run for the header record's run (the P twin
   of DU/Zd/ZdDeflPostGU: its tail with the P names, the U tail being ZdDeflPostZcP's srep_at_run's g-form). The model's
   keep facts through the header states are model-level and shared with U: block ids (ZDefKeepG.deflate_core_g_gk),
   gzhead (ZtKeepD.gzk_deflate_core_g), the size fields (DU/ZtSizeKeepG).
   r2 (w-r2, the twin of ZdDeflPostGU r2): the result's twin is byte-normal (ZdNormW.normw X); srep_at_run_g takes no
   dsk_bytes of X. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel Trees DeflateLz DeflateBlk
  Deflate GzHeader DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p DeflBlkApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD ZDefStatus ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdDeflRepZcP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdDeflPostZcP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflatePost DeflInvBk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import ZtSizeKeepD ZtSizeKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdNormW.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     speed (             ,                 step 1): no zify_cheap_cleanup pass in lia *)

Corollary szg_deflate_core_g_fields : forall gzh s flush,
  let X := fst (deflate_core_g gzh s flush) in
  ds_w_bits X = ds_w_bits s /\ ds_w_mask X = ds_w_mask s /\ ds_hash_bits X = ds_hash_bits s
  /\ ds_hash_mask X = ds_hash_mask s /\ ds_hash_shift X = ds_hash_shift s /\ ds_window_size X = ds_window_size s
  /\ ds_pending_buf_size X = ds_pending_buf_size s.
Proof.
  intros gzh s flush X. pose proof (szg_deflate_core_g gzh s flush) as E. fold X in E. unfold szk in E.
  injection E as E1 E2 E3 E4 E5 E6 E7. repeat split; assumption.
Qed.

(** the block ids through deflate_core_g: a state deflateStateCheck refuses comes back as is, else ZDefKeepG *)
Lemma bk_deflate_core_g : forall gzh s flush, DeflInvBk.bk (fst (deflate_core_g gzh s flush)) = DeflInvBk.bk s.
Proof.
  intros gzh s flush. destruct (deflateStateCheck s) eqn:D.
  - unfold deflate_core_g. rewrite D. reflexivity.
  - exact (proj1 (ZDefKeepG.deflate_core_g_gk gzh s flush D)).
Qed.

(* ===================================================================== *)
(** ** srep_at after the header record's run *)
(* ===================================================================== *)

Lemma windowA_normw : forall (m : mem) p X, DS6p.ds6p_windowA m p X -> DS6p.ds6p_windowA m p (normw X).
Proof.
  intros m p X H. unfold DS6p.ds6p_windowA in *. rewrite normw_window, amap8_len.
  intros i Hi. rewrite amap8_get. exact (cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

Lemma pendA_normw : forall (m : mem) p X, DS6p.ds6p_pendA m p X -> DS6p.ds6p_pendA m p (normw X).
Proof.
  intros m p X H. unfold DS6p.ds6p_pendA in *. rewrite normw_pending_buf, amap8_len.
  intros i Hi. rewrite amap8_get. exact (cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

(*                the 11-15 / G08 chain of srep_at_after_n, kept word for word as each slot's fallback *)
Local Ltac fbn X := first [ unfold normw; autorewrite with dsf; assumption
                          | rewrite normw_window, amap8_len; assumption
                          | rewrite normw_pending_buf, amap8_len; assumption
                          | assumption
                          | destruct X; assumption ].

(** ZdDeflPostZcP.srep_at_after for the byte-normal twin normw X, without dsk_bytes of X *)
Lemma srep_at_after_n : forall (m m' : mem) L HA pv z ds S p gh z' X,
  (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegs m m' -> (zsrep_hz AddrP.f_zcalloc AddrP.f_zcfree) m' pv S z' -> ds_gzhead X = gh ->
  DS6p.ds6p_scalars m' S p X -> DS6p.ds6p_arrays m' S X -> tree_lens X ->
  DS6p.ds6p_windowA m' p X -> DS6p.ds6p_prevA m' p X -> DS6p.ds6p_headA m' p X -> DS6p.ds6p_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepP.dsk_ranges X -> ZdRepP.dsizesP X -> ZdRepP.dsk_inv X S p ->
  (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m' L HA pv z' (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh z' X SA WM ZS' GX SC AR TL WA PA HDA PBA
         ESB EWB EPB EHB EBB LW LP LH LB RG SZ IV.
  (*               (G08 speed,      /     ; statement unchanged): the 21 premises of srep_at_after in their order, each
     closed by its own term. normw changes only the window and pending_buf, so every other field of normw X is X's by
     conversion (as               's ZdNormW.DEQs_normw fix). Was: one [all: first [unfold normw; autorewrite with dsf;
     assumption | ..]] over all 21 goals (the dsf setter base on each one, 5.0 to 5.5 s u). Each slot keeps the old chain
     as its fallback. *)
  refine (srep_at_after m m' L HA pv z ds S p gh z' (normw X) SA WM ZS'
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
  [ first [exact GX | fbn X] | first [exact SC | fbn X] | first [exact AR | fbn X] | first [exact TL | fbn X]
  | exact (windowA_normw _ _ _ WA) | first [exact PA | fbn X] | first [exact HDA | fbn X] | exact (pendA_normw _ _ _ PBA)
  | first [exact ESB | fbn X] | first [exact EWB | fbn X] | first [exact EPB | fbn X] | first [exact EHB | fbn X] | first [exact EBB | fbn X]
  | first [rewrite normw_window, amap8_len; exact LW | fbn X] | first [exact LP | fbn X] | first [exact LH | fbn X]
  | first [rewrite normw_pending_buf, amap8_len; exact LB | fbn X]
  | first [exact RG | fbn X] | first [exact SZ | fbn X] | exact (normw_bytes X) | first [exact IV | fbn X] ].
Qed.

(** ZdDeflPostU.srep_at_run with deflate_core_g gzh as the model of the run *)
Lemma srep_at_run_g : forall (m m' : mem) L HA pv z ds S p gh (inb : list Z) cap flush inp outp resv ma
    (gzh : gz_header),
  let X := fst (deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush) in
  (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds S p gh -> wmono psegs m m' ->
  DeflBlkApi6p.ZR6p m' S p (ZdDeflRepZcP.zp_of inp outp resv) X ->
  DeflBlkApi6p.lzk (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) X ->
  zmsgP (cs_msg (ds_strm X)) = Some ma ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepP.dsk_ranges X -> dinv_m X ->
  (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m' L HA pv (zstrm_of_cs (ds_strm X)) (set_gzhead (normw X) (ds_gzhead ds)) S p gh.
Proof.
  intros m m' L HA pv z ds S p gh inb cap flush inp outp resv ma gzh X SA WM ZR LZ EMA TIR TOR ADR DTR RG IM.
  pose proof SA as SA0. destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  pose proof (DeflInvBk.dkeep_of_bk _ _
                (bk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_gzhead set_strm] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = gh).
  { pose proof (ZtKeepD.gzk_deflate_core_g gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
      as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. reflexivity. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_gzhead] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (szg_deflate_core_g_fields gzh (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))) flush)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepP.dsizesP X) by exact (dsizes_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  assert (IV : ZdRepP.dsk_inv X S p).
  { pose proof SA as SA2. destruct SA2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IV0).
    apply (dsk_inv_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia. }
  apply (srep_at_after_n m m' L HA pv z ds S p gh _ X SA WM
           (zsrep_after m m' pv S z inp outp resv (ds_strm X) ma ZS WM ZL EMA TIR TOR ADR DTR) GX
           SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB); try lia.
  all: assumption.
Qed.
