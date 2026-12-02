(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): the source opened, at the call's entry (unit-d's ZdCopyU
   front, on the ASan image): from A_copyCS.copy_call_stmtA's source premises (srep_defA at the current block map, the
   stream in a block of LB, dest apart from the stream and the source's blocks), its twin dt at S / p / gh, the cells the
   walks read (layer D's src_dcA / src_zsA / src_arrsA as A_dcKitC.srcC), and where each of its six runs lies: in a
   block of the caller's list, apart from dest's 112 bytes, above the image. NEW. *)
(*           ED.2 (                            ;                    YES to proof-only SPEED editions), SUPERSEDES the            
   ed.1 bdb1587a: PROOF-ONLY. deq_coreC (              l.2183: l.47 at 2.41 s) and deq_symC no longer inject the whole 45-field
   dcoreq tuple: each projects only the fields it uses by one f_equal of a 45-slot pattern (memory
   dcoreq-injection-projection-speed; patterns by                    , 45 slots checked), then injects the small tuple. The
   five statements are unchanged; the kernel compare (kc_X both ways, old ed.1 vs this text under a private root) holds for all
   five names. No Section, no Definition, no module alias in this text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU ZdTwinU.   (* model only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcKitC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dcSrcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ZA0 := (ZRepA.hka_za ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (ZRepA.hka_zf ZRepA.HKA_FA).

(** the twin's fields deflateCopy reads are the model state's *)
Lemma deq_coreC : forall s t, ZdDeqU.DEQs s t ->
  ds_status t = ds_status s /\ ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s
  /\ ds_lit_bufsize t = ds_lit_bufsize s /\ ds_gzhead t = ds_gzhead s /\ ds_wrap t = ds_wrap s.
Proof.
  intros s t (DR & _). unfold DeflateDeq.DREL, DeflateDeq.DRELh in DR. destruct DR as (C & _).
  (*           speed (   ,      SLOW l.47: 2.41 s): no 45-way injection; project the six fields used (positions status 1,
     wrap 5, gzhead 6, w_size 9, hash_size 14, lit_bufsize 30; memory dcoreq-injection-projection-speed), then inject the
     6-tuple *)
  pose proof (f_equal (fun x => match x with (st, _, _, _, wr, gz, _, _, ws, _, _, _, _, hs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => (st, wr, gz, ws, hs, lb) end) C) as P.
  clear C. unfold DeflateDeq.dcoreq in P. cbv beta iota in P.
  injection P as E1 E5 E6 E9 E14 E30.
  repeat split; first [assumption | symmetry; assumption].
Qed.

(** zlib 1.4: the symbol run deflateCopy copies lies inside the twin's pending_buf (the model state's dsk_symA) *)
Lemma deq_symC : forall s t, ZdDeqU.DEQs s t -> ZdRepA.dsk_symA s -> ZdRepA.dsk_symA t.
Proof.
  intros s t (DR & _) SY. unfold DeflateDeq.DREL, DeflateDeq.DRELh in DR. destruct DR as (C & _).
  unfold ZdRepA.dsk_symA in *.
  (*           speed (   ): project the three fields used (pending_buf_size 2, lit_bufsize 30, sym_next 31) *)
  pose proof (f_equal (fun x => match x with (_, pb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lb, sn, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => (pb, lb, sn) end) C) as P.
  clear C. unfold DeflateDeq.dcoreq in P. cbv beta iota in P.
  injection P as E2 E30 E31.
  replace (ds_sym_next t) with (ds_sym_next s) by (first [exact E31 | symmetry; exact E31]).
  replace (ds_lit_bufsize t) with (ds_lit_bufsize s) by (first [exact E30 | symmetry; exact E30]).
  replace (ds_pending_buf_size t) with (ds_pending_buf_size s) by (first [exact E2 | symmetry; exact E2]).
  exact SY.
Qed.

Lemma deq_blksC : forall s t, ZdDeqU.DEQs s t -> LibRepA.def_blksA t = LibRepA.def_blksA s.
Proof.
  intros s t DQ. pose proof (ZdTwinU.DEQs_def_blks s t DQ) as E.
  unfold LibInvD.def_blks, LibInvD.oblk in E. unfold LibRepA.def_blksA, LibRepA.oblkA. exact E.
Qed.

(** a range inside a block the map names, apart pointwise from [pd, pd + 112), is apart from it *)
Lemma apart_ptwC : forall a n pd, 0 < n -> (forall x, pd <= x < pd + 112 -> ~ (a <= x < a + n)) ->
  pd + 112 <= a \/ a + n <= pd.
Proof.
  intros a n pd N H. destruct (Z_le_gt_dec (pd + 112) a) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (a + n) pd) as [L2|L2]; [right; exact L2|]. exfalso. apply (H (Z.max a pd)); lia.
Qed.

Theorem src_openC : forall (LB LBL : list ablk3) (bl : list (N * (aptrA * Z))) (m : mem) (HA : Z -> option Z) pv z ds pd,
  ZdRepA.srep_defA m (LibRepA.bmapA bl LBL) HA pv z ds ->
  (exists b, In b LB /\ ab3_addr b <= pv /\ pv + 112 <= ab3_addr b + ab3_size b) ->
  (forall a, pd <= a < pd + 112 ->
     ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA bl LBL) (LibRepA.def_blksA ds) a) ->
  exists dt S p gh (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 z0 z1 wsrc psrc hsrc bsrc : list byte),
    ZdDeqU.DEQs ds dt
    /\ ZdRepA.srep_defA_at_hz ZA0 ZF0 32 m (LibRepA.bmapA bl LBL) HA pv z dt S p gh
    /\ ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds /\ ZdRdiDefU.dsk_rdi ds z
    /\ srcC m pv S (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) z0 z1 (ds_w_size dt) (ds_hash_size dt)
         (ds_lit_bufsize dt) wsrc psrc hsrc bsrc
    /\ Forall (fun iv => (exists k, In k (LB ++ LBL) /\ ab3_addr k <= fst iv /\ fst iv + snd iv <= ab3_addr k + ab3_size k)
                         /\ (pd + 112 <= fst iv \/ fst iv + snd iv <= pd) /\ AddrAU.img_hi <= fst iv)
         (srcC_ivls pv S (dc_src dt p S (ds_slid dt) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15) (ds_w_size dt) (ds_hash_size dt)
            (ds_lit_bufsize dt))
    /\ ds_status dt = ds_status ds /\ ds_w_size dt = ds_w_size ds /\ ds_hash_size dt = ds_hash_size ds
    /\ ds_lit_bufsize dt = ds_lit_bufsize ds.
Proof.
  intros LB LBL bl m HA pv z ds pd SR (bv & IBV & BV1 & BV2) PDX.
  unfold ZdRepA.srep_defA, ZdRepA.srep_defA_hz in SR.
  change (ZRepA.hka_hdr ZRepA.HKA_FA) with 32 in SR.
  destruct SR as (dt & DQ & (S & p & gh & SAt) & R4 & LG & SY & RD).
  destruct (deq_coreC ds dt DQ) as (Est & Ews & Ehs & Elb & _ & _).
  pose proof (deq_blksC ds dt DQ) as EBK.
  pose proof SAt as (ZS & PS & S0 & S8 & SH & GZ & SC & ARR & TL & RG & DSZ & DB & WA & PA & HA' & PB & BLK & WR & AP & INV
                     & SHA).
  destruct (src_dcA m _ HA pv z dt S p gh SAt) as (b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & b13 & b14 & b15 & SDC).
  pose proof WR as (_ & _ & _ & _ & _ & WPV). rewrite PS in WPV.
  pose proof INV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SIH & _ & _ & _ & WIH & _ & _ & _ & PIH & _ & _ & _ & HIH
                     & _ & _ & _ & BIH & _ & _ & VIH & _).
  rewrite PS in VIH.
  destruct (src_zsA m pv S z ZS WPV VIH) as (z0 & z1 & ZV).
  destruct (src_arrsA m _ HA pv z dt S p gh SAt) as (wsrc & psrc & hsrc & bsrc & WS & PSS & HS & BS).
  exists dt, S, p, gh, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, z0, z1, wsrc, psrc, hsrc, bsrc.
  split; [exact DQ|]. split; [exact SAt|]. split; [exact R4|]. split; [exact LG|]. split; [exact SY|].
  split; [exact RD|].
  split; [apply srcC_intro; cbn [c_win c_prv c_hd c_pb dc_src]; assumption|].
  split; [| repeat split; assumption].
  (* the six runs *)
  unfold ZdRepA.dsizesA in DSZ.
  destruct DSZ as (DZ1 & DZ2 & DZ3 & DZ4 & DZ5 & DZ6 & DZ7 & DZ8 & DZ9 & DZ10 & DZ11 & DZ12 & DZ13 & DZ14).
  assert (WS2 : 0 < 2 ^ ds_w_bits dt) by (apply Z.pow_pos_nonneg; lia).
  assert (HS2 : 0 < 2 ^ ds_hash_bits dt) by (apply Z.pow_pos_nonneg; lia).
  assert (LB2 : 0 < 2 ^ (ds_hash_bits dt - 1)) by (apply Z.pow_pos_nonneg; lia).
  destruct BLK as (GS & GW & GP & GH & GB & _).
  (* a grant of the source's map: its block, its run apart from dest *)
  assert (GR : forall b P n, In b (LibRepA.def_blksA ds) -> ZRepA.grant_atA 32 (LibRepA.bmapA bl LBL) b P n -> 0 < n ->
            (exists k, In k (LB ++ LBL) /\ ab3_addr k <= P /\ P + n <= ab3_addr k + ab3_size k)
            /\ (pd + 112 <= P \/ P + n <= pd)).
  { intros b P n IB ([[pb Ab] nb] & Lb & EP & EN) N0. cbn [fst snd] in EP, EN.
    split; [exists (pb, Ab, nb); split; [apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ Lb)|
                                      unfold ab3_addr, ab3_size; cbn [fst snd]; lia]|].
    apply apart_ptwC; [exact N0|]. intros x Hx Rx. apply (proj2 (PDX x Hx)).
    exists b, (pb, Ab, nb). split; [exact IB|]. split; [exact Lb| unfold ab3_addr, ab3_size; cbn [fst snd]; lia]. }
  pose proof (ZdRepLawsA.in_def_blks dt) as (IS & IW & IP & IH & IB).
  rewrite EBK in IS, IW, IP, IH, IB.
  unfold srcC_ivls. cbn [c_win c_prv c_hd c_pb dc_src].
  apply Forall_cons; [cbn [fst snd]|].
  { destruct (GR _ S ZdRepA.DS_SIZE_A IS GS ltac:(unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE; lia)) as (K & AP').
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]|].
  { split; [exists bv; split; [apply in_or_app; left; exact IBV| lia]|].
    split; [| lia]. apply apart_ptwC; [lia|]. intros x Hx Rx. apply (proj1 (PDX x Hx)). unfold LibRepA.fp_strmA. lia. }
  apply Forall_cons; [cbn [fst snd]|].
  { destruct GW as (bw & Ebw & Gw).
    destruct (GR bw _ _ (IW bw Ebw) Gw ltac:(lia)) as (K & AP').
    rewrite DZ10 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]|].
  { destruct GP as (bp & Ebp & Gp).
    destruct (GR bp _ _ (IP bp Ebp) Gp ltac:(lia)) as (K & AP').
    rewrite DZ11 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]|].
  { destruct GH as (bh & Ebh & Gh).
    destruct (GR bh _ _ (IH bh Ebh) Gh ltac:(lia)) as (K & AP').
    rewrite DZ12 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
  apply Forall_cons; [cbn [fst snd]| apply Forall_nil].
  { destruct GB as (bb & Ebb & Gb).
    destruct (GR bb _ _ (IB bb Ebb) Gb ltac:(lia)) as (K & AP').
    rewrite DZ13 in K, AP'. split; [exact K|]. split; [exact AP'| lia]. }
Qed.
