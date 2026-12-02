(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TrInitApi6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdResetA2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdLiftKitA.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Definition ds6a_scalarsI (m : mem) (S : Z) (p : ds_ptrs) (ds : deflate_state) : Prop :=
  exists d, MemRel.fields Segs6a.s6a_segs m S dsl_layout (TrInitApi6a.dvals6a ds p S d).

Lemma scalarsI_ofA : forall (m : mem) S p ds, DS6a.ds6a_scalars m S p ds -> ds6a_scalarsI m S p ds.
Proof.
  intros m S p ds H.
  exists (nth 37 (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc ds p S) 0,
          nth 39 (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc ds p S) 0,
          nth 40 (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc ds p S) 0,
          nth 42 (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc ds p S) 0,
          nth 43 (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc ds p S) 0,
          nth 45 (dsl_vals AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc ds p S) 0).
  unfold TrInitApi6a.dvals6a. cbv beta iota zeta. rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdResetA2.list_upd_sameA. exact H.
Qed.

 
Definition dsk_rangesAI (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.

 
Definition dsizesAI (ds : deflate_state) : Prop :=
  9 <= ds_w_bits ds <= 15 /\ 8 <= ds_hash_bits ds <= 16
  /\ ds_w_size ds = 2 ^ ds_w_bits ds /\ ds_w_mask ds = ds_w_size ds - 1
  /\ ds_hash_size ds = 2 ^ ds_hash_bits ds /\ ds_hash_mask ds = ds_hash_size ds - 1
  /\ ds_hash_shift ds = (ds_hash_bits ds + 2) / 3
  /\ ds_lit_bufsize ds = 2 ^ (ds_hash_bits ds - 1)
  /\ arr_len (ds_window ds) = 2 * ds_w_size ds /\ arr_len (ds_prev ds) = ds_w_size ds
  /\ arr_len (ds_head ds) = ds_hash_size ds /\ arr_len (ds_pending_buf ds) = 4 * ds_lit_bufsize ds
  /\ ds_pending_buf_size ds = 4 * ds_lit_bufsize ds.

Lemma dsizesAI_of : forall ds, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsizesA ds -> dsizesAI ds.
Proof.
  intros ds (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & _ & A10 & A11 & A12 & A13 & A14).
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A10 (conj A11 (conj A12
           (conj A13 A14)))))))))))).
Qed.



Definition dsk_placeA (ds : deflate_state) (S : Z) (p : ds_ptrs) : Prop :=
  S mod 16 = 0 /\ AddrAUS.img_hi <= S /\ S + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A <= 2^47 /\ amem_rng S OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A
  /\ p_window p mod 16 = 0 /\ AddrAUS.img_hi <= p_window p
  /\ p_window p + arr_len (ds_window ds) <= 2^47 /\ amem_rng (p_window p) (arr_len (ds_window ds))
  /\ p_prev p mod 16 = 0 /\ AddrAUS.img_hi <= p_prev p
  /\ p_prev p + 2 * arr_len (ds_prev ds) <= 2^47 /\ amem_rng (p_prev p) (2 * arr_len (ds_prev ds))
  /\ p_head p mod 16 = 0 /\ AddrAUS.img_hi <= p_head p
  /\ p_head p + 2 * arr_len (ds_head ds) <= 2^47 /\ amem_rng (p_head p) (2 * arr_len (ds_head ds))
  /\ p_pending_buf p mod 16 = 0 /\ AddrAUS.img_hi <= p_pending_buf p
  /\ p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47
  /\ amem_rng (p_pending_buf p) (arr_len (ds_pending_buf ds))
  /\ AddrAUS.img_hi <= p_strm p /\ amem_rng (p_strm p) 112.

Lemma place_of_invA : forall ds S p, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_invA ds S p -> dsk_placeA ds S p.
Proof.
  intros ds S p (_ & _ & _ & _ & _ & _ & _ & _ & _ & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12
                 & P13 & P14 & P15 & P16 & P17 & P18 & P19 & P20 & P21 & P22 & _ & _).
  exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 (conj P9 (conj P10 (conj P11
           (conj P12 (conj P13 (conj P14 (conj P15 (conj P16 (conj P17 (conj P18 (conj P19 (conj P20 (conj P21
           P22))))))))))))))))))))).
Qed.

 
Definition dsk_invAI (ds : deflate_state) (S : Z) (p : ds_ptrs) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9 /\ dsk_placeA ds S p /\ ds_high_water ds = 0.

 
Definition srep_defA_atI0 (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) (S : Z) (p : ds_ptrs) (gh : Z) : Prop :=
  ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m pv S z
  /\ p_strm p = pv
  /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
  /\ ZRepA.gzh_addrA HA (ds_gzhead ds) gh
  /\ ds6a_scalarsI m S p (set_gzhead ds gh) /\ DS6a.ds6a_arrays m S ds /\ TreeModel.tree_lens ds /\ dsk_rangesAI ds
  /\ dsizesAI ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA ds
  /\ DS6a.ds6a_windowA m p ds /\ DS6a.ds6a_prevA m p ds /\ DS6a.ds6a_headA m p ds /\ DS6a.ds6a_pendA m p ds
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_blocksA hdr L ds S p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_wrA m ds S p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA pv S p ds /\ dsk_invAI ds S p
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m ds S p.

 
Definition srep_defA_atI (za zf hdr : Z) (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (z : zstrm)
    (ds : deflate_state) (S : Z) (p : ds_ptrs) (gh : Z) : Prop :=
  ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m pv S z
  /\ p_strm p = pv
  /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
  /\ ZRepA.gzh_addrA HA (ds_gzhead ds) gh
  /\ DS6a.ds6a_scalars m S p (set_gzhead ds gh) /\ DS6a.ds6a_arrays m S ds /\ TreeModel.tree_lens ds /\ dsk_rangesAI ds
  /\ dsizesAI ds /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA ds
  /\ DS6a.ds6a_windowA m p ds /\ DS6a.ds6a_prevA m p ds /\ DS6a.ds6a_headA m p ds /\ DS6a.ds6a_pendA m p ds
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_blocksA hdr L ds S p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_wrA m ds S p /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA pv S p ds /\ dsk_invAI ds S p
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m ds S p.

 

Lemma pend_agreeP : forall F (m m' : mem) p A S,
  DS6a.ds6a_pendA m p A -> MemRel.agree_out F m m' ->
  MemRel.disj_franges F (p_pending_buf p) (arr_len (ds_pending_buf A)) ->
  dsk_placeA A S p -> DS6a.ds6a_pendA m' p A.
Proof.
  intros F m m' p A S H AG D IV.
  destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & B16 & BI & B47 & _).
  unfold DS6a.ds6a_pendA in *.
  eapply MemRel.cells_agree_out; [exact AG | rewrite Z.mul_1_l; exact D | cbn; lia | | | exact H]; lia.
Qed.

Lemma dsk_shA_munchP : forall (m m' : mem) W ds ds' S p,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m ds S p -> munch W m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) ->
  dsk_placeA ds S p -> dsizesAI ds ->
  arr_len (ds_window ds') = arr_len (ds_window ds) -> arr_len (ds_prev ds') = arr_len (ds_prev ds) ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m' ds' S p.
Proof.
  intros m m' W ds ds' S p (H1 & H2 & H3 & H4 & H5 & H6) MU HW IV DZ LW LP LH LB.
  destruct IV as (_ & _ & S47 & SAM & _ & _ & W47 & WAM & _ & _ & P47 & PAM & _ & _ & H47 & HAM & _ & _ & B47 & BAM
                  & _ & STA).
  destruct DZ as (WB & HBr & EWS & _ & EHS & _ & _ & ELB & DLW & DLP & DLH & DLB & _).
  assert (WS9 : 512 <= ds_w_size ds) by (rewrite EWS; change 512 with (2 ^ 9); apply Z.pow_le_mono_r; lia).
  assert (HS8 : 256 <= ds_hash_size ds) by (rewrite EHS; change 256 with (2 ^ 8); apply Z.pow_le_mono_r; lia).
  assert (LB0 : 0 < ds_lit_bufsize ds) by (rewrite ELB; apply Z.pow_pos_nonneg; lia).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in *. rewrite LW, LP, LH, LB.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM, WAM, PAM, HAM, BAM, STA.
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m'); [lia | lia | lia | exact HW | exact H1 | exact MU]|].
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m'); [lia | lia | lia | exact HW | exact H2 | exact MU]|].
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m'); [lia | lia | lia | exact HW | exact H3 | exact MU]|].
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m'); [lia | lia | lia | exact HW | exact H4 | exact MU]|].
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m'); [lia | lia | lia | exact HW | exact H5 | exact MU]|].
  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m'); [lia | lia | lia | exact HW | exact H6 | exact MU].
Qed.




Lemma srepAI_upd : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_defA_atI0 za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_arrays m' S ds' -> DS6a.ds6a_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  ds_pending_buf ds' = ds_pending_buf ds ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  TreeModel.tree_lens ds' -> dsk_rangesAI ds' -> dsizesAI ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA ds' -> dsk_invAI ds' S p ->
  srep_defA_atI za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DH SH' ZS' SC' AR' PB' EG EW EP EH EB
         ES EWB EPB EHB EBB TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & (_ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _
                    & _ & BIH & B47 & _ & _ & _) & _).
  unfold srep_defA_atI.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *. rewrite EH.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split; [exact PB'|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_blocksA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegsAUS m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W5 WM)| exact (wr_at_transport psegsAUS m m' _ _ W6 WM)]. }
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.




Lemma srepAI_upd2 : forall za zf hdr (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_defA_atI za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  disjoint_from W (S + 212) 5669 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m' ds' S p ->
  ZRepA.zsrepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.zmsg_defA za zf m' pv S z' -> DS6a.ds6a_scalars m' S p (set_gzhead ds' gh) ->
  DS6a.ds6a_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  ds_pending_buf ds' = ds_pending_buf ds -> arr_len (ds_head ds') = arr_len (ds_head ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  (forall mm, DS6a.ds6a_arrays mm S ds -> DS6a.ds6a_arrays mm S ds') ->
  TreeModel.tree_lens ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_rangesA ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsizesA ds' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_bytesA ds' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_invA ds' S p ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros za zf hdr m m' L HA pv z z' ds ds' S p gh W SA MU WM DW DP DB DT SH' ZS' SC' HD' EG EW EP EB EH
         ES EWB EPB EHB EBB ARC TL' RG' DZ' BY' DI'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  pose proof DI as (_ & _ & (_ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _
                    & _ & BIH & B47 & _ & _ & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA_at_hz.
  split; [exact ZS'|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|].
  split; [rewrite EG; exact GZ|].
  split; [exact SC'|].
  split; [apply ARC; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.arrays_agreeA _ m m' S ds AR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.munch_agreeA W m m' MU)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_frA W _ _ DT) ltac:(clear - S0; lia)
                              ltac:(clear - S47; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47; lia))|].
  split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact BY'|].
  split.
  { unfold DS6a.ds6a_windowA in *. rewrite EW.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *. rewrite EP.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split; [exact HD'|].
  split.
  { unfold DS6a.ds6a_pendA in *. rewrite EB.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
                                     | clear - B47; lia]. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_blocksA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_boutA, LibRepA.def_blksA in *.
    rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EB, EH. exact BL. }
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_wrA in *. rewrite EW, EP, EB, EH. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegsAUS m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W5 WM)| exact (wr_at_transport psegsAUS m m' _ _ W6 WM)]. }
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_apartA in *; rewrite EW, EP, EB, EH; exact AP|].
  split; [exact DI' | exact SH'].
Qed.

 

Lemma srepAI0_keep : forall za zf hdr (m m' : mem) L HA pv z ds S p gh W,
  srep_defA_atI0 za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsAUS m m' ->
  disjoint_from W pv 112 -> disjoint_from W S 5968 -> disjoint_from W (p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (p_prev p) (2 * arr_len (ds_prev ds)) -> disjoint_from W (p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (p_pending_buf p) (arr_len (ds_pending_buf ds)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_shA m' ds S p ->
  srep_defA_atI0 za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros za zf hdr m m' L HA pv z ds S p gh W SA MU WM DV DS DW DP DH DB SH'.
  pose proof SA as (ZS & PS & S0 & S8 & S13 & GZ & (dd & SC) & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP
                    & DI & SL).
  pose proof DI as (_ & _ & (_ & SIH & S47 & _ & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _
                    & _ & BIH & B47 & _ & _ & _) & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  unfold srep_defA_atI0.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.zsrep_munchA _ za zf W m m' pv S z ZS MU WM DV)|].
  split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact S13|]. split; [exact GZ|].
  split; [exists dd; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.fields_munchA _ W m m' S _ _ 5968 SC DS6a.ds6a_layout_within MU DS
                              ltac:(clear - S0; lia) ltac:(clear - S47; lia))|].
  assert (DT : disjoint_from W (S + 212) 5669) by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_subA W S 5968 _ _ DS); clear; lia).
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.arrays_agreeA _ m m' S ds AR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.munch_agreeA W m m' MU)
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.disj_frA W _ _ DT) ltac:(clear - S0; lia) ltac:(clear - S47; lia))|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZ|]. split; [exact BY|].
  split.
  { unfold DS6a.ds6a_windowA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | clear; lia | clear - WIH; lia
                                     | clear - W47; lia]. }
  split.
  { unfold DS6a.ds6a_prevA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact PA | exact MU | exact DP | clear; lia | clear - PIH; lia | clear - P47; lia]. }
  split.
  { unfold DS6a.ds6a_headA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact HD | exact MU | exact DH | clear; lia | clear - HIH; lia | clear - H47; lia]. }
  split.
  { unfold DS6a.ds6a_pendA in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdLiftKitA.cells_munchA; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | clear; lia | clear - BIH; lia
                                     | clear - B47; lia]. }
  split; [exact BL|].
  split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.dsk_wrA in *. destruct WR as (W1 & W2 & W3 & W4 & W5 & W6).
    split; [exact (wr_at_transport psegsAUS m m' _ _ W1 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W2 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W3 WM)|]. split; [exact (wr_at_transport psegsAUS m m' _ _ W4 WM)|].
    split; [exact (wr_at_transport psegsAUS m m' _ _ W5 WM)| exact (wr_at_transport psegsAUS m m' _ _ W6 WM)]. }
  split; [exact AP|]. split; [exact DI | exact SH'].
Qed.
