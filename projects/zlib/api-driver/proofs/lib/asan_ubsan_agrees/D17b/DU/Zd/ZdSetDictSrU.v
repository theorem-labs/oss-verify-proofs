(*         (ZD2_U, deflateSetDictionary,           ): srep_at across deflateSetDictionary's own stores before the
   first fill_window (ZdSetDictRawU's sd_pre1 .. sd_setup): wrap = 0; strstart = block_start = insert = 0 after
   CLEAR_HASH (ZdParamsU.srep_clear); strm->adler on the wrap = 1 path; the two input cursors. ZdParamsU's
   srep_set_strategy pattern. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU ZdRepU ZdFrameU ZdSmallU ZdUpdU ZdCellsU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZdStmt2DU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* every lia below runs on a cleared context: with srep's fifteen apartness disjunctions in scope, lia splits them all *)

(** wrap = 0: + 0x104 *)
Lemma srep_set_wrap0 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> munch [(S + 48, S + 52)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__wrap) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_wrap X 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HWR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & _ & _ & _ & A_sw & A_sp & A_sh & A_sb & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB0 & BU0 & _).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_wrap X 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [clear - A_sw; lia | exact I].
  - cbn [disjoint_from]. split; [clear - A_sp; lia | exact I].
  - cbn [disjoint_from]. split; [clear - A_sh; lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [clear - A_zs; lia | exact I]].
  - eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | clear - S0 SH; lia | clear - S0 SH; lia | cbn [disjoint_from]; clear - S0 SH; lia ]
                   | apply rw_C4_cell; exact HWR ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | clear - S0 SH; lia | clear - S0 SH; lia | cbn [disjoint_from]; clear - S0 SH; lia ]
                   | apply rw_C4_cell; exact HWR ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [clear - S0 SH; lia | exact I]
                              | clear - S0 SH; lia | clear - S0 SH; lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_wrap ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [clear - A_sb; lia | exact I]
                      | clear - IB0; lia | right; clear - IB0 BU0; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in *. destruct RG as (R1 & R2 & R3 & R4 & R5).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [cbn [ds_wrap set_wrap]; clear; lia | exact R5].
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. split; [cbn [ds_wrap set_wrap]; clear; lia | exact (proj2 DIv)].
Qed.

(** strstart = block_start = insert = 0 (after CLEAR_HASH): + 0x18c .. + 0x194 *)
Lemma srep_set_szero : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__insert) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_insert (set_block_start (set_strstart X 0) 0) 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HI HB HS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & _ & _ & _ & A_sw & A_sp & A_sh & A_sb & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB0 & BU0 & _).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_insert (set_block_start (set_strstart X 0) 0) 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. repeat split; clear - A_sw; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sp; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sh; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; repeat split; clear - A_zs; lia].
  - eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | clear - S0 SH; lia | clear - S0 SH; lia | cbn [disjoint_from]; clear - S0 SH; lia ]
                   | apply rw_C4_cell; exact HI | apply rw_C4_cell; exact HS | apply rw_C8_cell; exact HB ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | clear - S0 SH; lia | clear - S0 SH; lia | cbn [disjoint_from]; clear - S0 SH; lia ]
                   | apply rw_C4_cell; exact HI | apply rw_C4_cell; exact HS | apply rw_C8_cell; exact HB ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; repeat split; clear - S0 SH; lia
                              | clear - S0 SH; lia | clear - S0 SH; lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_insert set_block_start set_strstart ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; repeat split; clear - A_sb; lia
                      | clear - IB0; lia | right; clear - IB0 BU0; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in *. destruct RG as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [cbn [ds_strstart set_insert set_block_start set_strstart]; clear; lia | exact R6].
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv in *.
    destruct DIv as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19
                     & I20 & I21 & I22 & I23).
    refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj _ (conj I8 (conj _ (conj I10 (conj I11 (conj I12
             (conj I13 (conj I14 (conj I15 (conj I16 (conj I17 (conj I18 (conj I19 (conj I20 (conj I21 (conj I22 _))))))))))))))))))))));
      cbn [ds_strstart ds_insert ds_window_size set_insert set_block_start set_strstart]; clear - I7 I9; lia.
Qed.

(* ===================================================================== *)
(** ** zlib 1.4 (                 ): deflateSetDictionary's CLEAR_HASH stores `s->slid = 0` AFTER the memset, together
    with insert / block_start / strstart (ZdSetDictRawU.sd_mret), so the head stores and the struct stores are two
    steps here: clear_head (CLEAR_HASH without slid), then the four zeroed scalars. *)

(** CLEAR_HASH's two head stores, without `slid = 0`: [clear_hash X] is [set_slid (clear_head X) 0] by computation *)
Definition clear_head (s : deflate_state) : deflate_state :=
  let s := set_head s (arr_set (ds_head s) (ds_hash_size s - 1) NIL) in
  set_head s (arr_fill (ds_head s) 0 (ds_hash_size s - 1) 0).

Lemma clear_hash_head : forall s, clear_hash s = set_slid (clear_head s) 0.
Proof. intros s. reflexivity. Qed.

(** head[hash_size - 1] = 0 and the rest zeroed (ZdParamsU.srep_clear without the slid cell) *)
Lemma srep_clear_head : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p + 2 * (ds_hash_size X - 1), DSLayout.p_head p + 2 * ds_hash_size X);
         (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size X - 1))] m m' ->
  wmono psegs m m' ->
  MemRel.cell psegs m' (DSLayout.p_head p + 2 * (ds_hash_size X - 1)) 2 0 ->
  MemRel.cells psegs m' (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0) ->
  srep_at m' L HA pv z (clear_head X) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM CL CR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  assert (HS0 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6u.ds6u_SIZE in *.
  unfold clear_head, NIL. cbn [ds_head ds_hash_size set_head].
  eapply (srep_at_upd2 m m' L HA pv z z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_wh EHL HS0. repeat split; lia.
  - cbn [disjoint_from]. clear - A_ph EHL HS0. repeat split; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; clear - A_zh EHL HS0; repeat split; lia].
  - clear - SC MU A_sh EHL HS0 S0 SH.
    eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             eapply cell_munch; [exact C | exact MU | lia | lia | cbn [disjoint_from]; repeat split; lia ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh EHL HS0 S0 SH; repeat split; lia | lia | lia].
  - unfold DS6u.ds6u_pendA in *. cbn [ds_pending_buf set_head].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; clear - A_hb EHL HS0; repeat split; lia
                      | clear - DIv; unfold dsk_inv in DIv; lia | right; clear - DIv; unfold dsk_inv in DIv; lia | reflexivity].
  - unfold DS6u.ds6u_headA, MemRel.cells. cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set.
    intros i Hi. rewrite (ZdReset2U.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - EHL HS0 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size X - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size X - 1) by (clear - EHL Hi Hg; lia). exact CL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - unfold dsizesU in *. cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set. exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set. exact DIv.
Qed.

(** insert = slid = block_start = strstart = 0 (zlib 1.4's stores after CLEAR_HASH's memset): srep_set_szero with the
    slid cell at S + 5960 *)
Lemma srep_set_szero14 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936); (S + 5960, S + 5964)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__insert) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrU.o_deflate_state__strstart) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_insert (set_block_start (set_strstart (set_slid X 0) 0) 0) 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HI HSL HB HS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & _ & _ & _ & A_sw & A_sp & A_sh & A_sb & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB0 & BU0 & _).
  unfold DS6u.ds6u_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_insert (set_block_start (set_strstart (set_slid X 0) 0) 0) 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. repeat split; clear - A_sw; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sp; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sh; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; repeat split; clear - A_zs; lia].
  - eapply fields_upd; [exact SC | reflexivity |].
    intros k o w v v' HL HV HV' C.
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | clear - S0 SH; lia | clear - S0 SH; lia | cbn [disjoint_from]; clear - S0 SH; lia ]
                   | apply rw_C4_cell; exact HI | apply rw_C4_cell; exact HS | apply rw_C8_cell; exact HB
                   | apply rw_C4_cell; exact HSL ]
           | ]).   (*             speed: do 60 as two sentences *)
    do 30 (destruct k as [|k];
           [ cbn in HL, HV, HV'; injection HL as <- <-; injection HV as <-; injection HV' as <-;
             first [ eapply cell_munch; [exact C | exact MU | clear - S0 SH; lia | clear - S0 SH; lia | cbn [disjoint_from]; clear - S0 SH; lia ]
                   | apply rw_C4_cell; exact HI | apply rw_C4_cell; exact HS | apply rw_C8_cell; exact HB
                   | apply rw_C4_cell; exact HSL ]
           | ]).
    destruct k; cbn in HL; discriminate.
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; repeat split; clear - S0 SH; lia
                              | clear - S0 SH; lia | clear - S0 SH; lia].
  - unfold DS6u.ds6u_pendA in *; cbn [set_insert set_block_start set_strstart set_slid ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; repeat split; clear - A_sb; lia
                      | clear - IB0; lia | right; clear - IB0 BU0; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in *. destruct RG as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [cbn [ds_strstart set_insert set_block_start set_strstart set_slid]; clear; lia | exact R6].
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv in *.
    destruct DIv as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19
                     & I20 & I21 & I22 & I23).
    refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj _ (conj I8 (conj _ (conj I10 (conj I11 (conj I12
             (conj I13 (conj I14 (conj I15 (conj I16 (conj I17 (conj I18 (conj I19 (conj I20 (conj I21 (conj I22 _))))))))))))))))))))));
      cbn [ds_strstart ds_insert ds_window_size set_insert set_block_start set_strstart set_slid]; clear - I7 I9; lia.
Qed.

(** a change inside the z_stream: the struct and the four arrays keep their cells *)
Lemma srep_zs : forall (m m' : mem) L HA pv z z' X S p gh lo hi,
  srep_at m L HA pv z X S p gh -> munch [(lo, hi)] m m' -> wmono psegs m m' -> pv <= lo -> hi <= pv + 112 ->
  zsrep m' pv S z' -> srep_at m' L HA pv z' X S p gh.
Proof.
  intros m m' L HA pv z z' X S p gh lo hi SAt MU WM L1 L2 ZS'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply fields_munch; [exact SC | exact DS6u.ds6u_layout_within | exact MU
                               | cbn [disjoint_from]; unfold DS6u.ds6u_SIZE; split; [clear - A_zs L1 L2; lia | exact I]
                               | clear - S0; lia | unfold DS6u.ds6u_SIZE; clear - SH; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [clear - A_zs L1 L2; lia | exact I]
                                    | clear - S0; lia | clear - SH; lia]|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZs|]. split; [exact DB8|].
  split; [eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [clear - A_zw L1 L2; lia | exact I]
                            | clear - IW; lia | right; clear - IW WU; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PA | exact MU | cbn [disjoint_from]; split; [clear - A_zp L1 L2; lia | exact I]
                            | clear - IP; lia | right; clear - IP PU; lia | reflexivity]|].
  split; [eapply arr_munch; [exact HD | exact MU | cbn [disjoint_from]; split; [clear - A_zh L1 L2; lia | exact I]
                            | clear - IH; lia | right; clear - IH HU; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [clear - A_zb L1 L2; lia | exact I]
                            | clear - IB; lia | right; clear - IB BU; lia | reflexivity]|].
  split; [exact BLK|].
  split; [unfold dsk_wr in *; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  exact (conj APt DIv).
Qed.

(** zsrep across new input cursors (+ 0x1bc / + 0x1c0) *)
Lemma zsrep_cursors : forall (m m' : mem) pv S z (a b : word),
  zsrep m pv S z -> munch [(pv, pv + 12)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (pv + AddrU.o_z_stream__next_in) [C8 a] ->
  rw_cells psegs m' (pv + AddrU.o_z_stream__avail_in) [C4 b] ->
  zsrep m' pv S z.
Proof.
  intros m m' pv S z a b ZS MU WM NI AI.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & EMA & CMS) & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  unfold zsrep, zsrep_hz.
  split; [eapply rw_cells_transport; [exact CST | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZA | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZF | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact COP | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTI | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTO | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CDT | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CAD | exact MU | exact WM | cbn; lia]|].
  split; [exists ma0; split; [exact EMA | eapply rw_cells_transport; [exact CMS | exact MU | exact WM | cbn; lia]]|].
  split.
  { exists a, b, no, ao, rs. split; [exact NI|]. split; [exact AI|].
    split; [eapply rw_cells_transport; [exact CNO | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAO | exact MU | exact WM | cbn; lia]|].
    eapply rw_cells_transport; [exact CRS | exact MU | exact WM | cbn; lia]. }
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj PV0 (conj PV8 PVH)))))).
Qed.

(** zsrep across strm->adler (the wrap = 1 path's adler32 of the dictionary) *)
Lemma zsrep_adler : forall (m m' : mem) pv S z ad,
  zsrep m pv S z -> munch [(pv + 96, pv + 104)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (pv + AddrU.o_z_stream__adler) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2^64 ->
  zsrep m' pv S (zs_set_adler ad z).
Proof.
  intros m m' pv S z ad ZS MU WM AD ADR.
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
