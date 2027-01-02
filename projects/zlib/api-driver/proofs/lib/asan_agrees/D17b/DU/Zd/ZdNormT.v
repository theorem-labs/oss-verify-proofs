(*              (Part D, the deflate top, W r3 / F0b,           ): the NORMAL twin of the call. [normT X] is X with every
   array memory holds by its low bytes reduced to them: prev, head, the six tree halves and bl_count to 16 bits, depth to
   8, and the two 32-bit match pointers (match_start, prev_match) to 32 bits. srep_at says nothing about those cells
   beyond their low bytes, so a twin can hold any Z there; the run's SAFE (fw_wf, the arm bridges' DRUN / cty) needs them
   in range (                        ). normT X has the same memory representation as X (srep_at_normT), stays a twin
   wherever the model state's own cells are in range (DEQs_normT), and has cty by construction (cty_normT). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateInvKeep DeflateInv TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel FillWinMem STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdNormW.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdNormT () := KReplay.lz_vm "#$81I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00I99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees2E18DSLayout7ds_ptrs00I:!soT8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t-U4D17b3D6U4DS6u<ds6u_scalarsC!t|r:set_gzheadC!vpX6STowerCfields_eqm_transfer!up_6Segs6u8!uq$egs!vdd;!vd$l!xk$!ssd9!ss$valsC;!sqY2DU2Zd7ZdNormT5normT!wGZMemRel6!wG%!x3`:!x3,!y~f6ZIface3arr!stf4Prog3blk!}fs5cstrm00K!~f~te01K!#5G05Logic3and01I!sA72eq00C56Stdlib6ZArith6BinInt1Z6moduloC!#5\`6p_strm!t4<3pow!#8_=Z02!sa=mul!u4=of_natK!#8R:3nat!#9>-!sE7!vT9!vo$0!v5b=p_pending_buf!uY=add!t8b8p_window!x7eprev!slehead!~Zm6wrap3!#>OG!x=94True!#?{-!|/21C!s@76eq_sym!#7Bh<!u:%_mod32K!ts=1!zm<4list02!#A$;4prod!#@~-!{U70K!seA1!}^@!tkC1!#?>r9ds_statu!#@@sCds!}T/_size!t2s>!t2-!#>nX!#BS@!t,,!t%s7ds_wrap!x>w!#DU%!v'vgzindex!u'wmetho!u't=ds_last_flush!u-ww!{?x!t$%bits!t$ymask!}Cw!#;k$!v1x8ds_ins_!x4t<ds_hash!u+x!t'+!x:w!t'+!x=w=!v5+hift!yCwblock_star!t,t?ds_match_length!v;wprev!t3%!t+sB!u4+availabl!zVt;ds_str!wCx>!u5+!t,x<ds_looka!#;+v>!xG'!yNyC!v9$x_chain!t2zA!t2&lazy!z^y8ds_level!zTzategy!}iwgood!v1y=ds_nice!t+}l!yO%ode!t+wd!t+|!#88$!t,|;ds_heap_len!t&|max!v5wlit_buf!#?^v!|X$ym_nex!#M,wsym_en!#K'wopt!x;w=!#RH%ic!t+w:!#;:&e!#I$winse!#<8t9ds_bi_buf!z=wbi_vali!#O:whigh_water!t+s7ds_s!u+v>set!#Da}?set!#BS~9set_dep!#@=t<set_bl_count!w<xbl_tree_dl!t,~e_fc!t,s@!w;$yn_d!u6z!t/2!u8~l!u8~!u8$l!u8z8set_!#K0v8!~o'!#iuh6amap16!#5ev!ts$!s~v!vtw?ds!x}~!t-3!{6u!t-'d!u6~!#3X~=!#Id$!u4z!t+/d!#Q4w!#:#]!}F0W5amap8!#3;sds!#<t$".
Local Open Scope Z_scope.

Definition amap16 (a : arr) : arr := arr_init (arr_len a) (fun i => wrap16 (arr_get a i)).

Definition normT (s : deflate_state) : deflate_state :=
  set_prev_match
    (set_match_start
       (set_depth
          (set_bl_count
             (set_bl_tree_dl
                (set_bl_tree_fc
                   (set_dyn_dtree_dl
                      (set_dyn_dtree_fc
                         (set_dyn_ltree_dl
                            (set_dyn_ltree_fc
                               (set_head (set_prev s (amap16 (ds_prev s))) (amap16 (ds_head s)))
                               (amap16 (ds_dyn_ltree_fc s)))
                            (amap16 (ds_dyn_ltree_dl s)))
                         (amap16 (ds_dyn_dtree_fc s)))
                      (amap16 (ds_dyn_dtree_dl s)))
                   (amap16 (ds_bl_tree_fc s)))
                (amap16 (ds_bl_tree_dl s)))
             (amap16 (ds_bl_count s)))
          (amap8 (ds_depth s)))
       (wrap32 (ds_match_start s)))
    (wrap32 (ds_prev_match s)).

Lemma amap16_len : forall a, arr_len (amap16 a) = arr_len a.
Proof. reflexivity. Qed.
Lemma amap16_get : forall a i, arr_get (amap16 a) i = wrap16 (arr_get a i).
Proof. intros a i. unfold amap16. exact (arr_get_init (arr_len a) (fun j => wrap16 (arr_get a j)) i). Qed.

Lemma wrap16_mod16 : forall v, wrap16 v mod 2 ^ 16 = v mod 2 ^ 16.
Proof. intros v. rewrite wrap16_mod. apply Z.mod_mod. lia. Qed.
Lemma wrap32_mod32 : forall v, wrap32 v mod 2 ^ 32 = v mod 2 ^ 32.
Proof. intros v. rewrite wrap32_mod. apply Z.mod_mod. lia. Qed.

(** two-byte cells hold the low 16 bits (any stride, any segments) *)
Lemma cells2_wrap16 : forall segs mem P st n f, MemRel.cells segs mem P st 2 n f ->
  MemRel.cells segs mem P st 2 n (fun i => wrap16 (f i)).
Proof.
  intros segs mem P st n f H i Hi. specialize (H i Hi). unfold MemRel.cell in *. rewrite H. f_equal.
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 2) with 16. symmetry. apply wrap16_mod16.
Qed.
Lemma cells1_wrap8' : forall segs mem P st n f, MemRel.cells segs mem P st 1 n f ->
  MemRel.cells segs mem P st 1 n (fun i => wrap8 (f i)).
Proof.
  intros segs mem P st n f H i Hi. specialize (H i Hi). unfold MemRel.cell in *. rewrite H. f_equal.
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 1) with 8. symmetry. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd.ZdNormW.wrap8_mod.
Qed.
Lemma cells_ext : forall segs mem P st w n f g, (forall i, f i = g i) ->
  MemRel.cells segs mem P st w n f -> MemRel.cells segs mem P st w n g.
Proof. intros segs mem P st w n f g E H i Hi. rewrite <- E. exact (H i Hi). Qed.

(** ===== the fields of normT ===== *)
Lemma normT_prev : forall s, ds_prev (normT s) = amap16 (ds_prev s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_head : forall s, ds_head (normT s) = amap16 (ds_head s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_lfc : forall s, ds_dyn_ltree_fc (normT s) = amap16 (ds_dyn_ltree_fc s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_ldl : forall s, ds_dyn_ltree_dl (normT s) = amap16 (ds_dyn_ltree_dl s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_dfc : forall s, ds_dyn_dtree_fc (normT s) = amap16 (ds_dyn_dtree_fc s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_ddl : forall s, ds_dyn_dtree_dl (normT s) = amap16 (ds_dyn_dtree_dl s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_bfc : forall s, ds_bl_tree_fc (normT s) = amap16 (ds_bl_tree_fc s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_bdl : forall s, ds_bl_tree_dl (normT s) = amap16 (ds_bl_tree_dl s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_blc : forall s, ds_bl_count (normT s) = amap16 (ds_bl_count s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_depth : forall s, ds_depth (normT s) = amap8 (ds_depth s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_ms : forall s, ds_match_start (normT s) = wrap32 (ds_match_start s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_pm : forall s, ds_prev_match (normT s) = wrap32 (ds_prev_match s). Proof. intros s; destruct s; reflexivity. Qed.
Lemma normT_core : forall s, dcoreq (normT s) = dcoreq s. Proof. intros s; destruct s; reflexivity. Qed.
(* the fields normT keeps (rewrite lemmas, never conversion: two record shapes compared by conversion can take minutes) *)
Lemma nT_status : forall s, ds_status (normT s) = ds_status s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending : forall s, ds_pending (normT s) = ds_pending s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending_out : forall s, ds_pending_out (normT s) = ds_pending_out s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pbs : forall s, ds_pending_buf_size (normT s) = ds_pending_buf_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_bi_valid : forall s, ds_bi_valid (normT s) = ds_bi_valid s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_bi_buf : forall s, ds_bi_buf (normT s) = ds_bi_buf s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_wrap : forall s, ds_wrap (normT s) = ds_wrap s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_strstart : forall s, ds_strstart (normT s) = ds_strstart s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_lookahead : forall s, ds_lookahead (normT s) = ds_lookahead s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_w_bits : forall s, ds_w_bits (normT s) = ds_w_bits s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_bits : forall s, ds_hash_bits (normT s) = ds_hash_bits s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_level : forall s, ds_level (normT s) = ds_level s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_w_size : forall s, ds_w_size (normT s) = ds_w_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_w_mask : forall s, ds_w_mask (normT s) = ds_w_mask s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_size : forall s, ds_hash_size (normT s) = ds_hash_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_mask : forall s, ds_hash_mask (normT s) = ds_hash_mask s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_hash_shift : forall s, ds_hash_shift (normT s) = ds_hash_shift s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_lit_bufsize : forall s, ds_lit_bufsize (normT s) = ds_lit_bufsize s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_window_size : forall s, ds_window_size (normT s) = ds_window_size s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_high_water : forall s, ds_high_water (normT s) = ds_high_water s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_insert : forall s, ds_insert (normT s) = ds_insert s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_gzhead : forall s, ds_gzhead (normT s) = ds_gzhead s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_window : forall s, ds_window (normT s) = ds_window s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending_buf : forall s, ds_pending_buf (normT s) = ds_pending_buf s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_heap : forall s, ds_heap (normT s) = ds_heap s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_self_blk : forall s, ds_self_blk (normT s) = ds_self_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_window_blk : forall s, ds_window_blk (normT s) = ds_window_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_prev_blk : forall s, ds_prev_blk (normT s) = ds_prev_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_head_blk : forall s, ds_head_blk (normT s) = ds_head_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_pending_buf_blk : forall s, ds_pending_buf_blk (normT s) = ds_pending_buf_blk s. Proof. intros s; destruct s; reflexivity. Qed.
Lemma nT_strm : forall s, ds_strm (normT s) = ds_strm s. Proof. intros s; destruct s; reflexivity. Qed.
#[local] Hint Rewrite nT_status nT_pending nT_pending_out nT_pbs nT_bi_valid nT_bi_buf nT_wrap nT_strstart nT_lookahead
  nT_w_bits nT_hash_bits nT_level nT_w_size nT_w_mask nT_hash_size nT_hash_mask nT_hash_shift nT_lit_bufsize
  nT_window_size nT_high_water nT_insert nT_gzhead nT_window nT_pending_buf nT_heap nT_self_blk nT_window_blk
  nT_prev_blk nT_head_blk nT_pending_buf_blk nT_strm normT_prev normT_head normT_lfc normT_ldl normT_dfc normT_ddl
  normT_bfc normT_bdl normT_blc normT_depth amap16_len amap8_len : nT.
(* the field lemmas first, the array lengths last: amap16_len also matches ds_prev (normT X) up to conversion, and
   the kernel then has to check that conversion the slow way (one Qed did not finish in 200 s) *)
Ltac nt_rw :=
  rewrite ?nT_status, ?nT_pending, ?nT_pending_out, ?nT_pbs, ?nT_bi_valid, ?nT_bi_buf, ?nT_wrap, ?nT_strstart,
    ?nT_lookahead, ?nT_w_bits, ?nT_hash_bits, ?nT_level, ?nT_w_size, ?nT_w_mask, ?nT_hash_size, ?nT_hash_mask,
    ?nT_hash_shift, ?nT_lit_bufsize, ?nT_window_size, ?nT_high_water, ?nT_insert, ?nT_gzhead, ?nT_window,
    ?nT_pending_buf, ?nT_heap, ?nT_self_blk, ?nT_window_blk, ?nT_prev_blk, ?nT_head_blk, ?nT_pending_buf_blk, ?nT_strm,
    ?normT_prev, ?normT_head, ?normT_lfc, ?normT_ldl, ?normT_dfc, ?normT_ddl, ?normT_bfc, ?normT_bdl, ?normT_blc,
    ?normT_depth;
  rewrite ?amap16_len, ?amap8_len.

(** ===== a twin stays a twin ===== *)
Lemma agree_wrap16 : forall lo hi a b, agree lo hi a b -> (forall i, lo <= i < hi -> 0 <= arr_get a i < 65536) ->
  agree lo hi a (amap16 b).
Proof. intros lo hi a b H R i Hi. rewrite amap16_get, (H i Hi). apply wrap16_id. specialize (R i Hi). lia. Qed.

Lemma prev_agree_wrap16 : forall Ins str ws p1 p2, 0 < ws -> prev_agree Ins str ws p1 p2 ->
  (forall i, 0 <= i < ws -> 0 <= arr_get p1 i < 65536) -> prev_agree Ins str ws p1 (amap16 p2).
Proof.
  intros Ins str ws p1 p2 W H R p Ip Lp. rewrite amap16_get, (H p Ip Lp). apply wrap16_id.
  assert (M : 0 <= p mod ws < ws) by (apply Z.mod_pos_bound; lia). specialize (R _ M). lia.
Qed.

(** a twin of s1 stays a twin after normalisation, when s1's own tree frequencies and match pointers are in range (its
    window / prev / head ranges come with DEQs' dcells) *)
Lemma DEQs_normT : forall s1 X, ZdDeqU.DEQs s1 X -> 0 < ds_w_size s1 ->
  (forall i, 0 <= i < L_CODES -> 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536) ->
  (forall i, 0 <= i < D_CODES -> 0 <= arr_get (ds_dyn_dtree_fc s1) i < 65536) ->
  (forall i, 0 <= i < BL_CODES -> 0 <= arr_get (ds_bl_tree_fc s1) i < 65536) ->
  0 <= ds_match_start s1 < 2 ^ 32 -> 0 <= ds_prev_match s1 < 2 ^ 32 ->
  ZdDeqU.DEQs s1 (normT X).
Proof.
  intros s1 X (DR & HZ & R) W RL RD RB RMS RPM.
  pose proof R as (_ & _ & _ & (_ & RP & RH) & _).
  unfold ZdDeqU.DEQs. split; [| split; [| exact R]].
  - unfold DREL, DRELh in DR |- *.
    destruct DR as (CORE & MS & PM & LENS & HD & WIN & PB & SB & FL & FD & FB & PRV).
    rewrite normT_core, normT_ms, normT_pm. autorewrite with nT.
    split; [exact CORE|].
    split; [intros C; rewrite (MS C); apply wrap32_id; lia|].
    split; [intros C; rewrite (PM C); apply wrap32_id; lia|].
    split; [exact LENS|].
    split; [exact (agree_wrap16 _ _ _ _ HD RH)|].
    split; [exact WIN|]. split; [exact PB|]. split; [exact SB|].
    split; [exact (agree_wrap16 _ _ _ _ FL RL)|].
    split; [exact (agree_wrap16 _ _ _ _ FD RD)|].
    split; [exact (agree_wrap16 _ _ _ _ FB RB)|].
    intros L0. destruct (PRV L0) as (Ins & HC & PA). exists Ins. split; [exact HC|].
    exact (prev_agree_wrap16 _ _ _ _ _ W PA RP).
  - (* zlib 1.4 (the HZ restatement): the pair reads the twin only through its prev, in the raw agreement *)
    destruct HZ as [HN HR]. split; [| exact HR].
    intros L0 M. destruct (HN L0 M) as (Ins & HC & HB & HE & PA).
    exists Ins. split; [exact HC | split; [exact HB | split; [exact HE |]]].
    rewrite normT_prev. exact (prev_agree_wrap16 _ _ _ _ _ W PA RP).
Qed.

(** ===== the normal twin's cells are in range ===== *)
Lemma u16a_amap16 : forall a, DeflateInvKeep.u16a (amap16 a).
Proof. intros a i _. rewrite amap16_get. apply wrap16_range. Qed.
Lemma u8a_amap8 : forall a, DeflateInvKeep.u8a (amap8 a).
Proof. intros a i _. rewrite amap8_get. apply wrap8_byte. Qed.

(* zin keeps every array but the input, which it empties *)
Lemma zin_arrays : forall s,
  ds_dyn_ltree_fc (DeflateInv.zin s) = ds_dyn_ltree_fc s /\ ds_dyn_ltree_dl (DeflateInv.zin s) = ds_dyn_ltree_dl s
  /\ ds_dyn_dtree_fc (DeflateInv.zin s) = ds_dyn_dtree_fc s /\ ds_dyn_dtree_dl (DeflateInv.zin s) = ds_dyn_dtree_dl s
  /\ ds_bl_tree_fc (DeflateInv.zin s) = ds_bl_tree_fc s /\ ds_bl_tree_dl (DeflateInv.zin s) = ds_bl_tree_dl s
  /\ ds_bl_count (DeflateInv.zin s) = ds_bl_count s /\ ds_depth (DeflateInv.zin s) = ds_depth s
  /\ ds_pending_buf (DeflateInv.zin s) = ds_pending_buf s /\ ds_window (DeflateInv.zin s) = ds_window s
  /\ ds_prev (DeflateInv.zin s) = ds_prev s /\ ds_head (DeflateInv.zin s) = ds_head s
  /\ cs_input (ds_strm (DeflateInv.zin s)) = DeflateInvKeep.arr0.
Proof. intros s. destruct s; repeat split; reflexivity. Qed.

Lemma cty_normT : forall s, ZdRepU.dsk_bytes s -> DeflateInvKeep.cty (DeflateInv.zin (normT s)).
Proof.
  intros s (BW & BP).
  destruct (zin_arrays (normT s)) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13).
  constructor.
  - rewrite E1, normT_lfc. apply u16a_amap16.
  - rewrite E2, normT_ldl. apply u16a_amap16.
  - rewrite E3, normT_dfc. apply u16a_amap16.
  - rewrite E4, normT_ddl. apply u16a_amap16.
  - rewrite E5, normT_bfc. apply u16a_amap16.
  - rewrite E6, normT_bdl. apply u16a_amap16.
  - rewrite E7, normT_blc. apply u16a_amap16.
  - rewrite E8, normT_depth. apply u8a_amap8.
  - rewrite E9, nT_pending_buf. exact BP.
  - rewrite E10, nT_window. exact BW.
  - rewrite E11, normT_prev. apply u16a_amap16.
  - rewrite E12, normT_head. apply u16a_amap16.
  - rewrite E13. exact DeflateInv.u8a_arr0.
Qed.

Lemma normT_ms_range : forall s, 0 <= ds_match_start (normT s) < 2 ^ 32.
Proof. intros s. rewrite normT_ms. apply wrap32_range. Qed.
Lemma normT_pm_range : forall s, 0 <= ds_prev_match (normT s) < 2 ^ 32.
Proof. intros s. rewrite normT_pm. apply wrap32_range. Qed.

(** ===== the same memory representation ===== *)
Lemma prevA_normT : forall (m : word -> option byte) p X, DS6u.ds6u_prevA m p X -> DS6u.ds6u_prevA m p (normT X).
Proof.
  intros m p X H. unfold DS6u.ds6u_prevA in *. rewrite normT_prev, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_prev X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.
Lemma headA_normT : forall (m : word -> option byte) p X, DS6u.ds6u_headA m p X -> DS6u.ds6u_headA m p (normT X).
Proof.
  intros m p X H. unfold DS6u.ds6u_headA in *. rewrite normT_head, amap16_len.
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_head X) i))); [intros i; rewrite amap16_get; reflexivity|].
  exact (cells2_wrap16 _ _ _ _ _ _ H).
Qed.

Lemma arrays_normT : forall (m : word -> option byte) S X, DS6u.ds6u_arrays m S X -> DS6u.ds6u_arrays m S (normT X).
Proof.
  intros m S X H. unfold DS6u.ds6u_arrays, DSLayout.dsl_arrays in *.
  rewrite normT_lfc, normT_ldl, normT_dfc, normT_ddl, normT_bfc, normT_bdl, normT_blc, normT_depth.
  assert (Eh : ds_heap (normT X) = ds_heap X) by (destruct X; reflexivity). rewrite Eh.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H1)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_ltree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H2)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H3)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_dyn_dtree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H4)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_fc X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H5)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_tree_dl X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H6)]|].
  split; [apply (cells_ext _ _ _ _ _ _ (fun i => wrap16 (arr_get (ds_bl_count X) i)));
          [intros i; rewrite amap16_get; reflexivity | exact (cells2_wrap16 _ _ _ _ _ _ H7)]|].
  split; [exact H8|].
  apply (cells_ext _ _ _ _ _ _ (fun i => wrap8 (arr_get (ds_depth X) i))); [intros i; rewrite amap8_get; reflexivity|].
  exact (cells1_wrap8' _ _ _ _ _ _ H9).
Qed.

(** the scalar fields: only match_start / prev_match change, each to a value with the same 4-byte cell *)
Lemma scalars_normT : forall (m : word -> option byte) S p X gh,
  DS6u.ds6u_scalars m S p (set_gzhead X gh) -> DS6u.ds6u_scalars m S p (set_gzhead (normT X) gh).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdNormT ()) [] "#$[/p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1O1g002;S19Q10Q11Q15O1O1O1pB1000g002]S1:g003;g004DS1;Q!s6$5dS1<f4f3f2g0072S1=f1f0O2O4g008Mg009^S1>f5f4g00:jS1?g00<7S1@Q1=f2f1O2f3f4O3Q!s8$g00=BS1Af2O1f1O2S1B!sE%f0Q1;g00>NS1CQ1>f6f5Q1?!s\%f0f2O2f4f5O3O5g00?RS1D!sE,1f3O2f5f6!t5'Q1Af1O!s=-O3i201HpB1120f2!uT%@ZS1EQ1:!s%CE!s+'!sSG!s%;E!s%4!sA2!s2+!sn?g00AhS1FQ19Q1FO1!s-;g00C4!sY$CQ1>p+02<p+02;!vR+g00DLS1Gfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5!yo%!yg$sp+028O2p+02:!tx$!xX&ElS1Hg00FGS1I!uw%FaS1Jg00GAS1K!sR%1g00HGS1Lg00HdS1M!|+$!{|&Ng00IBS1OQ1M!{a$S1Pg00I_S1Qg00J?S1RQ!s%7g00J^S1S!sm%T!s,%U!|I%O1S1VO1O2O2S1WO2S1XQ1XO3g00K=S1YQ!t|$Q1JfsQ1LQ1NQ1OQ1PQ1QQ!si$!s^$ZO2S1[Q1[O3S1\Q!s\-g00KXS1]!uU&Q!t1%^Q1^O3S1_!sQ/fq!sD&`Q1`O3S1a!so2LeS1bQ!sr+fpO2!sX&cQ1cO3S1d!sv0o!sD&eQ1eO3S1f!sD0nQ!u,%gQ1gO3S1h!sD/p+029!se&iQ1iO3S1j!se0l!sD&kQ1kO3S1l!sD0k!vJ4RQ!wF%O2!vQ%mQ1mO3S1n!s^0j!tc&oQ1oO3S1p!sD0i!sD&qQ1qO3S1r!sD0h!sD&sQ1sO3S1t!sD0g!sD&uQ1uO3S1v!v{2MBS1w!wl1xQ1xO3S1y!so0e!sD&zQ1zO3S1{!so2NJS1|!so1}Q1}O3S1~!sQ2OPS20!sQ021Q21O3S22!tB0b!u3%23Q23O3S24!sD0a!sD&5Q25O3S26!sD0`!sD&7Q27O3S28!sD0_!sD&9Q29O3S2:!sD0^!sD&;Q2;O3S2<!sD0]!u&&=Q2=O3S2>!sD0\!sb&?Q2?O3S2@!sD0[!sD&A!v$%PVS2Bf[O1!s=&CO3S2D!sX0Z!sA&EQ2EO3S2F!sD0Y!sD&GQ2GO3S2H!sD0X!sD&IQ1JQ2BfX!t7+JO3S2K!sS0W!sA&LQ2LO3S2M!sD0V!sD&NQ2NO3S2O!sD0U!sD&PQ2PO3S2Q!sD0T!sD&RQ2RO3S2S!sD0S!sD&TQ2TO3S2U!sD0R!sD&VQ2VO3S2W!sD0Q!sD&XQ2XO3S2Y!sD0P!sD&ZQ2ZO3S2[!sD/Q1bp+02<Q!#6k%2g00QgS2\Q12Q!s+,!#7&$2]!s,%^!#6;&O2S2_!xv&`Q2`O3S2!#4f/fI!tK&bQ2bO3S2c!tK1M!#A?/!t>%!s%2!tS&^O1S2d!tG+1S2eO1S2f!s8,!s<%g!t]&hQ2hO3S2i!ud@!tD02\!s%&14O1S2jO1S2k!t-1!ui%!#5T%2mQ2mO3S2!#4t0H!ui&oQ2oO3S2p!uiB2\Q!u=5!#8\%2rQ2rO3S2s!u=A!u1+!x#3!#<-'2tO1S2uO1S2vO1S2w!uM5x!tB&yQ2yO3S2z!uM0G!uM&{Q2{O3S2|!x8E2\Q2e!t621S2}!t6&~Q2~O3S30!t60D!t6%31Q31O3S3!#5b0C!sD&3Q33O3S34!v62!#;g,A!#;g&35Q35O3S3!#5q0A!sq&7Q37O3S3!#5q0@!sD&9Q39O3S3!#5q0?!sD&;Q3;O3S3!#5q0>!tF&=Q3=O3S3!#5q0=!sD&?Q3?O3S3!#5q0<!t$&AQ3AO3S3B!sD0;!sD&CQ3CO3S3!#5{0:!#<f3T!#<a'3EQ3EO3S3!#6809!sw&GQ3GO3S3!#6808!ty&IQ3IO3S3J!sD0!#6D%3KQ3KO3S3Lg00RLS3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3!t3$XO2S3YO2S3!s|$[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2g00RhS49!vj$XO2Q1HQ1\Q48Q!s:&[!s:&_Q47!s:'^!s:&aQ46!s:'`!s:&dQ45!s:'c!s:&fQ44!s:'e!s:&hQ43!s:'g!s:&jQ42!s:'i!s:&lQ41!s:'k!s:&nQ40!s:'m!s:&pQ3~!s:'o!s:&rQ3}!s:'q!s:&tQ3|!s:'s!s:&vQ3{!s:'u!s:&yQ3z!s:'x!s:&{Q3y!s:'z!s:&~Q3x!s:'}!s:%22Q3w!s:&21!s:&4Q3v!s:'3!s:&6Q3u!s:'5!s:&8Q3t!s:'7!s:&:Q3s!s:'9!s:&<Q3r!s:';!s:&>Q3q!s:'=!s:&@Q3p!s:'?!s:&DQ3og00SBS4:!s?$CQ2Ag00S^S4;f[O1O4!sN$FQ3n!sb'E!sb&HQ3m!s:'G!s:&KQ3lQ!sq&JQ2IQ4;fX!sl+MQ3k!sX'L!sX&OQ3j!s:'N!s:&QQ3i!s:'P!s:&SQ3h!s:'R!s:&UQ3g!s:'T!s:&WQ3f!s:'V!s:&YQ3e!s:'!{@&2[Q3d!s:'Z!s:&aQ3c!s:'!{+&2cQ3b!s:'b!s:&iQ3a!s:'h!s:&nQ3`!s:'!zH&2pQ3_!s:'!zH&2sQ3^!s:'r!s:&zQ3]!s:'y!s:&|Q3\!s:'{!s:%30Q3[!s:'~!s:&2Q3Z!s:&3!yx&34Q3Y!s:'!yx&36Q3X!s:'!yx&38Q3W!s:'!yx&3:Q3V!s:'!yx&3<Q3U!s:'!yx&3>Q3T!s:'!yx&3@Q3S!s:'!yx&3BQ3R!s:'A!s:&DQ3Q!s:'C!s:&FQ3P!s:'!yx&3HQ3O!s:'!yx&3JQ3N!s:'I!s:&LQ3M!s:'KO2g00U1O4!s$~!s$>Q1Dg00UMS4<g00Um!#VZ$VMS4=O2S4>g00VlS4?Q1:Q4=g00WLQ1VO4Q4<Q4>Q!s?'Q1PQ1U!s=6MQ16O1!sY9!#B[']O1S4@O1S4A!sR>7!snDuO1S4BO1S4C!sR@4AO1S4DO1!u&<!#E50!#D1%4E!#B`%4F!t,>8!tuC12Q2j!sp'GO1!#U4'!uP>k!sT%H!u%@4CO1S4I!sJ@2wO1S4J!uqJtO1S4KO1S4L!tO%M!tOADO1S4N!uw@2dO1S4O!wfAFO1!vdG\Q!wY'!sVC8!sG%!ui?2\!zi$!sr'!v<E15O1S4P!sYI2\Q!sQH4G!sGCH!ubB4I!t\IBO!x@$Q!t>CJ!suH2v!uSGM!tiILO1S4RO1S4SO!wSJ!zd%TO1S4UO1S4VO1S4W!t;GT!u/GN!u/IAO!yVN!#5H$XO!yVL!sQG4O!tMK2\Q!v}%!s|,!|~B!tX,!wb$YO1S4Z!sf/!ujFZ!t>Q2\Q!t6%[!s^N2\Q!sV1U!t6D4WO1S4\!sW%S4]!t4J!s\$!#Zl%S4_!uJM!z]$`O1S4a!sd'b!v`J`!sU%c!s,%d!tBC!#VH+\Q!~K%S4eO!w{Q!sVI4]O!wdK\O1S4f!tRI2\Q!sQH4_!uFL^!uF/!#6G<b!uFLaO1S4g!uFM!sQG4d!sG%T!srBcO!x9K!u%0!#qw%S4hO!v'G!s_,!sV0UO4g00WjS4iQ4>O1O3!s$~!s$>Q4<Q1:Q!#u_'!s6%g00XJS4jQ1=Q1Gfs!#x4~!#x4JOsS4kp+029O2S4l!ty'!#_^+!u1+YdS4mQ!sI/!#`+,g00[HS4n!sF$O2!s[+\gS4o!s[-g00^BS4p!s91_ZS4q!s91a4S4r!s91bOS4s!s91ciS4t!s91eGS4u!s91faS4v!s91h;S4w!uC0w!uf3iUS4x!sI0|!sI0Q!#rL+!sY'k4S4y!t71lMS4z!s91mjS4{!s91oGS4|!s9010dS4}!s912BS4~!s913aS50!s915AS51!s916_S52!s918BS53!s919^S54!s91;=S55!s91<ZS56!s91>9S57!s91?]S58!s91A?S59!s91BXS5:!s91D4S5;!s91ERS5<!s9-Q2_!sB+G0S5=!sB0g!s/'l!sK+HNS5>!sK0q!s/'x!sK+IlS5?!sK0}!sB+KKS5@!tc1LgS5A!sU/!{t11NCS5B!sF$S5C!{w'Q5C!sg+ObS5D!sz1Q>S5E!s91RYS5F!s91T4S5G!s91URS5H!s91VmS5I!s91XGS5J!s91YaS5K!s91[=S5L!s91\[S5M!s9&iQ1:!#6V~!#6VVQ4jQ1=g01^3g01_Rg01a2g01bLg01cig01eHg01fgg01hHg01iig01kJg01lkg01nDQ4kg01o]S5Ng020jQ4!#s/$2Q!s7$2B!s723Z!s725:!s726!sH38!sH39!sH3;8!s72<V!s7+g02>2g02?9!sJ,2BQ54!s511!s5+!#7y&5O!z`,!#7y0Q4mQ!sD/!z~-Q4n!sA$!zv+4o!sQ/4p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!ti0!#7B0Q4x!sD0!#7=@Q4y!t$0z!s40{!s40|!s40}!s40~!s4/50!s401!s402!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s4/!#66&Q5=!s=0!#612Q5>!sF0!#6+2Q5?!sF0!#6#%Q5@!tJ0A!s4/!yu05B!sA$S5P!#5p+P!s/'D!sk0E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s4&!#5>~!#5>DO3eQ!$AA'4l!vV$p+02<!$AA,!~I$!~E&!sG/O3epB0120i217ds_slid!s7$1i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsiz!w+%Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!$Nv~!$NvNi2t1dn0112t0001s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121f0O1O8Q1<!ug%Q1BO4!#;v'u2g!y^%ui2v1X!s1$vi2w1!y%%wi2x1S!s1$xi2y1!#<4$yo").
Qed.

Lemma tl_normT : forall X, TreeModel.tree_lens X -> TreeModel.tree_lens (normT X).
Proof. intros X H. unfold TreeModel.tree_lens in *. nt_rw. exact H. Qed.
Lemma rg_normT : forall X, ZdRepU.dsk_ranges X -> ZdRepU.dsk_ranges (normT X).
Proof. intros X H. unfold ZdRepU.dsk_ranges in *. autorewrite with nT. exact H. Qed.
Lemma sz_normT : forall X, ZdRepU.dsizesU X -> ZdRepU.dsizesU (normT X).
Proof.
  intros X H. unfold ZdRepU.dsizesU in *.
  rewrite nT_w_bits, nT_hash_bits, nT_w_size, nT_w_mask, nT_hash_size, nT_hash_mask, nT_hash_shift, nT_lit_bufsize,
    nT_window_size, nT_window, normT_prev, normT_head, nT_pending_buf, nT_pbs, !amap16_len.
  exact H.
Qed.
Lemma by_normT : forall X, ZdRepU.dsk_bytes X -> ZdRepU.dsk_bytes (normT X).
Proof. intros X H. unfold ZdRepU.dsk_bytes in *. autorewrite with nT. exact H. Qed.
Lemma wa_normT : forall (m : word -> option byte) p X, DS6u.ds6u_windowA m p X -> DS6u.ds6u_windowA m p (normT X).
Proof. intros m p X H. unfold DS6u.ds6u_windowA in *. autorewrite with nT. exact H. Qed.
Lemma pba_normT : forall (m : word -> option byte) p X, DS6u.ds6u_pendA m p X -> DS6u.ds6u_pendA m p (normT X).
Proof. intros m p X H. unfold DS6u.ds6u_pendA in *. autorewrite with nT. exact H. Qed.
Lemma bl_normT : forall hdr L X S p, ZdRepU.dsk_blocks_hz hdr L X S p -> ZdRepU.dsk_blocks_hz hdr L (normT X) S p.
Proof. intros hdr L X S p H. unfold ZdRepU.dsk_blocks_hz, ZdRepU.dsk_bout, LibInvD.def_blks in *. nt_rw. exact H. Qed.
Lemma wr_normT : forall (m : word -> option byte) X S p, ZdRepU.dsk_wr m X S p -> ZdRepU.dsk_wr m (normT X) S p.
Proof. intros m X S p H. unfold ZdRepU.dsk_wr in *. nt_rw. exact H. Qed.
Lemma ap_normT : forall pv S p X, ZdRepU.dsk_apart pv S p X -> ZdRepU.dsk_apart pv S p (normT X).
Proof. intros pv S p X H. unfold ZdRepU.dsk_apart in *. nt_rw. exact H. Qed.
Lemma iv_normT : forall X S p, ZdRepU.dsk_inv X S p -> ZdRepU.dsk_inv (normT X) S p.
Proof. intros X S p H. unfold ZdRepU.dsk_inv in *. nt_rw. exact H. Qed.

Lemma srep_at_normT : forall (m : word -> option byte) L HA pv z X S p gh,
  ZdRepU.srep_at m L HA pv z X S p gh -> ZdRepU.srep_at m L HA pv z (normT X) S p gh.
Proof.
  intros m L HA pv z X S p gh H. unfold ZdRepU.srep_at, ZdRepU.srep_at_hz in *.
  destruct H as (ZS & PS & S0 & S8 & SH & GZ & SC & AR & TL & RG & SZ & BY & WA & PA & HDA & PBA & BL & WR & AP & IV).
  split; [exact ZS|]. split; [exact PS|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [rewrite nT_gzhead; exact GZ|].
  split; [exact (scalars_normT m S p X gh SC)|].
  split; [exact (arrays_normT m S X AR)|].
  split; [exact (tl_normT X TL)|].
  split; [exact (rg_normT X RG)|].
  split; [exact (sz_normT X SZ)|].
  split; [exact (by_normT X BY)|].
  split; [exact (wa_normT m p X WA)|].
  split; [exact (prevA_normT m p X PA)|].
  split; [exact (headA_normT m p X HDA)|].
  split; [exact (pba_normT m p X PBA)|].
  split; [exact (bl_normT _ L X S p BL)|].
  split; [exact (wr_normT m X S p WR)|].
  split; [exact (ap_normT pv S p X AP)|].
  exact (iv_normT X S p IV).
Qed.
