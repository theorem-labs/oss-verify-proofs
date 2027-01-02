(*              (Part D, the deflate top, W r3 / F0b,           ): the NORMAL twin of the call. [normT X] is X with every
   array memory holds by its low bytes reduced to them: prev, head, the six tree halves and bl_count to 16 bits, depth to
   8, and the two 32-bit match pointers (match_start, prev_match) to 32 bits. srep_at says nothing about those cells
   beyond their low bytes, so a twin can hold any Z there; the run's SAFE (fw_wf, the arm bridges' DRUN / cty) needs them
   in range (                        ). normT X has the same memory representation as X (srep_at_normT), stays a twin
   wherever the model state's own cells are in range (DEQs_normT), and has cty by construction (cty_normT). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters DeflateDeq Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateInvKeep DeflateInv TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel FillWinMem STower DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require DS6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdNormW.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdNormT () := KReplay.lz_vm "#$iGI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V2DU2Zd6ZdDeqU4DEQsI47Corelib4Init5Logic3and!t/Y!u83:!u8&Deq4DREL!u']8ZdHzNewU4HZ14!u,82eq00!s@,7Numbers7BinNums1Z!uJi!w\0:ds_pendingK!tH?1!tHt>!tH,_outC56Stdlib6ZArith6BinInt1Z2le!tJxblock_start!t-t;ds_str!t'y<ds_lookahead!|Td6dcells!ttt=ds_high_water!tud7deq_gze!y=>!w0u9ds_w_siz!z@u7L_CODES!t#g6ZIface7arr_ge!u}u?ds_dyn_ltree_fc!#3/?2!sD=8positive!sKI3!w;uD!w;m!v@8d!v@&!t/t8BL!u1z=ds_bl_!u/{>ds_match!#6h%!}u;3pow!uRxprev!tP%C;!t,U4D17b!#47$7ZdNormT5normT!u?=mul!#47xind!vBv7!vB&!#:Ewhash!#6>yds_headK!#D-;1!#BB19Datatypes4pro!#DNi4Prog3blk!t;<6option00!#Gws5cstrm!#Ffs6dcoreq!#Ex8or!#EZu9MIN_MATCH!#7?w!#4,$length!#56wprev!t-n!#=e-len!u%y!#HG%buf!#;S{!#>m$dl!t/|d!t/{!#;Z-!t,v;!t,%count!#5ozp!t#t8ds_dep!{Ji!#3v,5!sH$!#<><add!{ixlit_buf!#:<w;ds_sym_nextC!#:@7not!whxlevel!#V\9x!#7bh>!tB&InvHash6hc_inv!y+r:prev!sM%!v_88eq_ind_r!#6pm6wrap32!sxn3arr!#EMi6amap16!tkn9!ue%_i!#A{2!#A`,list01I4!}S&9micromega:ZM!s1';!}h%!t[$!#]V-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!t8J5!t8E7!#Vo=N!tV>!#HI&2!xW<8B!vY&C!{H@CZ!sT$Checker_soun!#K?82eq!#K>>bool00K!sFA1!tZA=!tZ0C!|><4find!#4&i<!s@$_wrap16!uo:x01!t<jA!#8I+!tA&!t#j9nT!#SL&!swi>nT!#Gp/!s|i7nT!#CH$!sui:normT!#U:$!sxphea!ywk9!sx%lfc!swqd!swsb!swl:!#=f$!#OHZ!ss0W5amap8!sne9!sn$!tb$!u\i8!z;&m!svqms!{1qcore!v\]!#x%'3HZn!smf2P!#XWt:!#XW&es!tpf5FWQ14!sof9pend_view!#Og<sub!v,t9ds_insertI45stdpp9bitvector;definitions2bv00I9!u^VE18DSLayout7ds_ptrs!#N=X!zt$3D6U4DS6u<ds6u_scalar!#w[t:set_gzheadC!ukY6STowerCfields_eqm_transf!#xRX!us+6Segs6u8!ut$egs!vhe;!vh$l!wh$!ste9!st$vals!vW[MemRel6!vW%!wDa:!wD,K!y9s!$1=11!}n<6moduloC!|Kb6p_strm!t5=of_nat!#G{;3nat!#JB=!sE$1!tsc=p!#D6/!stb8p!#E}&!vZeprev!smf!#py0!#}J<1!#\i74True00!#Zg76eq_sy!#>^j<!#Wz%mod32K!tZ=1!#XAA2I!yG@!#O&=prod!$5Du9ds!}$$u!#8CtC!#l~0!#wV|wr!#heu9ds!#:P&!#Ajvgzindex!u,xmetho!u,u=ds_last_flush!u0xw_bits!t%zmask!t%t>!$%x'!{Fy8!#E#$_!w6u!$%~'!w9x!t++!w<x=!$+2'hif!#oWtB!#}t'availab!$CquC!t2$x_chain!$#+zA!t3&lazy!$3s%!t1s!$E%%ategy!xVxgood!u2z=ds_nice!t,~l!xS%ode!t,xd!t,}!$KR$!t-};!$#7%!$,bw!t'+ma!#<Rt:!#|t%en!#>Zxopt!v3x=!#Cr%ic!t,x9ds_bi!$1qw;!t%%vali!w9u7ds_s!t#w>set!$Cn-!t-s?set!$FC/!x@tset!$0jl!t%0<set!$3s|>!t+&!$6$z!t-0!$Kdu@!w?$!$9A~!t02!u:~!$<^|!t02!$R=vset_!#Ojw8!~z'".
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
  apply FillWinMem.Z_to_le_bytes_eqm. change (8 * Z.of_nat 1) with 8. symmetry. apply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd.ZdNormW.wrap8_mod.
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
  ltac2:(KReplay.run1z (kr_t_ZdNormT ()) [] "#+e2p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g001QS11f1f0O2g002WS12g0032S13f2f1O2Q!s7$4FS14!s7/5NS15g005hS16g006FS17f2O1g007bS18O3Q15Q!sB$8@S19f3O1Q18O3pB1000!sl%9`S1:g00:<S1;!sd&;\S1<f2O!t9%Q1:Q18g00=9S1=!s=+g00>WS1>f2O1!sL'<!sg&?_S1?!sP%g00A>S1@!u0%!s$/g00BGS1A!t'%BcS1Bf3!t'%6!tE+f0O2S1CQ1Af0g00D>S1DO2O2S1E!ti/EWS1F!ua%FjS1Gf6O1f1O3S1HO2Q1AQ1Hg00HKS1Ig00HiS1JQ!s%Og00INS1KO1!s$'S1L!s/'M!s<,!sD,NO2O2!w/%i201ipB1120!uQ'!uG+J3S1O!uG%P!uG+Q!uB'KLS1Qf7!uB'R!uB&RQ!t,/!t$:LmS1S!t$%T!t$5NGS1Uf8!t$'V!t$&V!t$8!w-,OfS1Wf7!wl%AQ!s2%g00QFQ1I!vI$!vA$S1X!s6$LO1O2S1YO2!y`1QcS1Zf8!sm+!s2$Q!sN'1f9g00SBS1[!sJ%!t\+!s+>f0Q13f4f3!t8&4f5f4!s2&5!v;$7f5!{f&!s8'9f6!{x3!tq$;!sP%<f5!{i0Q1=!s8->!sK%!{_'!s3$?!sF'@!tL%!s$/!td&6f5!td26!td47!td:!sP$<f6!td4!s8,>!sK%!td'!s3$?!sF'@!tL%!tb/A!sh$B!xA'6Q!|f-!yC%Q1Gf:!y>'\!sZ&\!z@;!{'3Q1Qf;!sd']!sd&]!sd;!zg3Q1Uf<!sd'^!sd&^!zb?Q1Wf;!z]-;!yn-!sI+Zf<!z9-<!z90=Q1[!sE%!z4K4f8f7!xB29!xB4:!xB:!sP$<f9!xB4!s8,>!sK%!xB'!s3$?!sF'@f9f8!xB9:!xB@=!vv'_!sZ&_!xBO>!sd'`!sd&`!xBO?!sd'a!sd&a!xBC>!xB->!xB9?!xB-?!sI+f6!w_0@!w_4A!w_:!sP$<f@!w_4!s8,>!sK%!w_'!s3$?!sF'@f@f?O!~_3!tV'A!tV4B!tV:!sP$<fA!tV4!s8,>!sK%!tV'!s3$?!sF'@fAf@!tT/1fBQ1[!sE%f0!ta,C!ta4D!ta:!s>$<fD!ta4!s8,>!sK%!ta'!s3$?!sF'@fDfC!v72!t#$E!t#%E!t#4!s8,>!sK%!t#'!s3$?!sF'@fEfD!u`/FQ1[!sC%f0!t2&G!t2%G!t24H!t2-H!t2/!s3$?!sF'@fHfG!u13!sg$I!sg-I!sg/!s3$?!sF'@fIfH!tq,JQ1[!sA%!tq&!sr$K!sr-L!sr/!s3$?fL!sr'LfK!tY->fM!sS/!s3$?fM!sS'MfL!tE'NQ1[!s?%f0Q1>fO!s^&!#?+1TOS1bQ1XQ1BfQO1!ul4!#?5%TlS1cfR!~5'dO!}?%dQ1IQ1MO1S1eO!~=7!t</!t1-!t/5VGS1f!t/,g!t/&g!#A@FW`S1h!t%=Y>S1i!t%,j!t%&j!t%6!se,<fQ!vz%Q!vz'QfP!vz'RQ1[!s?%!#8t+!u`1!vq'S!vq:Q1cfT!t`'k!t`&kQ!vdJT!ua8Q1ffU!sz'l!sz&l!v_DQ1h!sw<i!sw,m!sw&m!vU=!tu3U!tu<V!s|'n!s|&n!tuH!sw;i!sw,o!sw&o!#9g=<fU!xJ%U!xJ'UfT!xJ'VQ1[!s?%!xJ;BfW!uO<X!tV'p!tV&p!uOHX!uO<Y!sw'q!sw&q!uO@X!uO%X!uO'XfWO!#NI$ZWS1rQ13fYQ1[!sG%S1s!s`$4!s:0t!s:$!#9'&YO!#9'2ZO!#9'8!sP$<fYO!#6v2!s8,>!sK%!t{'!s3$?!sF'@!tT-!s$,S1u!sc&5g00[2S1vQ!s%~!s%J6Q16O2!s'~!s'~6!x}$[RS1w!s0$\_S1xQ1w!wL%!s0?g00]AO2S1yg00^ZS1z!z-%z!x1$3!#V2$`0S1{Q1:g00`JS1|g00aeS1}!xU':Q!s:$cFS1~!s:%S!#3G$!yv%W!y+%WfZO1!yz/2!#@W'Z!sH%Z!sH3!zt'g00dfS21!sS$c!{q&!s5+!t@$!tz$!sv&!s@&f!sO1f!sO<i!sO1i!sO:g00f9S22!sT022!s}<G!s}1G!s}=gYS23!s}13!s}<Q!s}1Q!s}=i:S24!s}14!s}<U!s}1U!s}=j[S25!s}15!sT=l:S26!sT16!sT=mWS27!sT17!sT,!sQ0o0S28!sQ18!sQ'!#3u-!s$/!{6$10JS29Q18Q1h!z7%i!s,'XO1O4!zZ$!sF%?!s?%c!s,'!sF09fYO1g011_S2:!s5&!#6^%O2!y/&Q!yE&!s[&g012<S2!#6X$2:Q!s0%g013\S2<!s`?!t]$D!y\&!yr'!sB/O!xy&!y7'!sB/S!x>&!xT'4g0159S2=!|m'15RS2!#7q%8O3O1S2?g016lS2@Q16p-!#SB%!s212g017FS2Af0Q2:Q1<f[!sg%2S2BQ1B!s5%i!s,%f!s,%hf[O1O6g018`S2Cf0Q!sQ-!sJ&f!~f$5O2i213InspB012!#=T'!xF:!uA$yQ1zQ1[!vg$1Q1z!#3W$!sD${!#4V$Q1}!s;$!#4e%Q1~!s5%S2D!#4`,Q1[!s=$1Q1W!u#$!#4e-D!sM'Z!sM-Z!sM3!|n3c!tf+S2E!#4m-Z!}G:f!sW+!#4r-!sT;i!t,-F!#4z-!sW:22!sW-G!#4}-!t0;G!sW-H!#5,-!t0;3!u7523!t,<Q!t,-I!#55-!t,;4!t,64!t,<U!t,-J!#5=-!t,;5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'!{q7!{u'!#58'Z!};%ZO1Q2F!#541!sB$!zA$Q2E!#50-!s8$:!#DJ'!tk&!y5&Q2G!sR+2;!sR'!s0'<!sR<!#4q'!s>$H!#4m4!s>$I!#4i4!s>$JO4Q!#4`&Q2>f!#F3&O1Q!#4S?Q!#4N,\!#4N'KQ1B!s5%i!s,%f!s,%hf\O1O6Q!#4I$!sL,!sE&!}K$[!wU$5O2!#4GDO2fT!u%$y!#4<%Q1z!#30$Q!#4C1\O!#4C/!s5$S2L!#A}-!tP$Wf]!#4>1L!sH'Z!sH%Z!sH3!#493!tP$!#41,!t;&M!#446!sR1f!sR'N!#426!sR1i!sR'O!#4,6!sR022!sR'P!#4$6!s~1G!sR'Q!#3{6!s~13!sR'R!#3y6!s~1Q!sR'S!#3t6!s~14!sR'T!#3r6!s~1U!sR'U!#3m6!s~15!sR'V!#3k6!sR16!sR'W!#3i6!sR17!sR'X!#3g3!sO18!sO'Y!#3eI!|R/!xo%!#3i0!s?$c!s,'!sF09!s<$!#3m$!sF$!tt&!x}&!y;'!#3q,\!#3q'!s0$<!sV@!#3u'!t&$G!sB4O!xa&!xw'!#3}3!sB$!x;%!#4%0!s?$!#A^%Z!#4+L^O!#4+&[Q1B!s5%i!s,%f!s,%hf^!#4+,!sL,!sE&f!~8$!#4#GQ!#3e1]O!#3e/!s5$S2\!#3e-]O1Q1W!tP$!#3e-\!#3e+!sH$Z!sH3!z9,M!{Y'c!t/%!zV0N!sC'f!sC6O!sC'i!sC6P!z['2!sC6Q!s`'G!sC6R!s`'3!sC6S!s`'Q!sC6T!s`'4!sC6U!s`'U!sC6V!~&,!sC5W!}s,!sC5X!}d,!sC+!s@%Y!}U,!s@&!xb7O!}R3!wv$i!s,'\!}R4!s?$c!s,'!sF09!s<$!}R%!sF$!tb&!wK&!#7X&!}R-]!}R+!s0$<!sV@!}R+!t&$G!sB4O!w\&!#7<&!}R4!sB$!#6X$!}R1!s?$8O3S2]O1S2^!}UM_O!}U'_Q1B!s5%i!s,%f!s,%hf_!}U-!sL,!sE&!}\$!}UG!xb'!#Ku&]!#Jb$z!|h%Q!}q2^O!}q0!s5$S2`!#Ku1^!sj%W!tq$!}v/`!sM'Z!sM-Z!sM31!#960!#Ku$!tf$S2a!#:j+c!tM%!#9g4!#AP$]O!#Ku1!sT;i!t,-b!sW,i!sW;!#Ku$!sW&c!#:M+2!t0<G!sW-d!t0,G!t0<3!u7523!t,<Q!t,-e!t,,Q!t,<4!t,64!t,<U!t,-f!t,,U!t,<5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'O!#4`7!#4b1!#;\,2b!#4^1!sB$!zA$Q2a!#4Z-^!#4Z'!sI$!tk&!y5&Q2c!#4V-^!#4V'!s0$<!sR<!#4R'!s>$d!#4N4!s>$e!#4J4!s>$f!#4F1^O!#KuT`!#4@'gQ1B!s5%i!s,%f!s,%hf`!#4@,!sL,!sE&!}K$_O!#KuN0!#4&/_O!#4&/!s5$!#>r-_!#3z$`!#3S1!sV'`!se%!#4-%!tb%Zfa!#KeB_!yU-1c!sl%S2h!#3|6!sR1f!sR'i!#3z6!sR1i!sR'j!#3u6!sR022!sR'k!#3p6!s~1G!sR'l!#3k6!s~13!sR'm!#3i6!s~1Q!sR'n!#3d6!s~14!sR'o!#3b6!s~1U!sR'p!#3]6!s~15!sR'q!#3[6!sR16!sR'r!#3Y6!sR17!sR's!#3W3!sO18!sO't!#3UI!|B/!xo%!#3Y0!s?$c!s,'!sF09!s<$!#3]$!sF$!tt&!x}&!y;'!#3a,`!#3a'!s0$<!sV@!#3e'!t&$G!sB4O!xa&!xw'!#3m3!sB$!x;%!#3q0!s?$!#3qQbO!#3q&uQ1B!s5%i!s,%f!s,%hfb!#3q,!sL,!sE&f!~5$!#A3J!#3#&aO!#3#/a!#3#$b!#3#:h!zs'c!s`%!yp0i!sC'f!sC6j!sC'i!sC6k!yu'2!sC6l!s`'G!sC6m!s`'3!sC6n!s`'Q!sC6o!s`'4!sC6p!s`'U!sC6q!}D,!sC5r!}5,!sC5s!|~,!sC+!s@%t!|o,!s@&O!|j8!|l2!wv$i!s,'`!|l4!s?$c!s,'!sF09!s<$!|l%!sF$!tb&!wK&!#6r&!|l-a!|l+!s0$<!sV@!|l+!t&$G!sB4O!w\&!#6V&!|l4!sB$!#5r$!|l1a!|lVc!|l+vQ1B!s5%i!s,%f!s,%hfc!|l-!sL,!sE&!|s$!|lE!xZ'!#Jw&a!#Id$z!|`%!sD$!#=s,b!}3%!}B'!s5$S2w!#Jw1b!sj%W!to$!#Jw-w!sM'Z!sM-Z!sM31!#8H0!#Jw$!tf$S2x!#9|+c!tM%!#8y4!#@R$!sW&y!sW,f!sW<i!sW-z!sW,i!sW;!#Jz$!sW&{!#9b+2!t0<G!sW-|!t0,G!t0<3!sW+!t,,3!t,<Q!t,-}!t,,Q!t,<4!t,64!t,<U!t,-~!t,,U!t,<5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'O!#4]F!#:t,2z!#4Y1!sB$!zD$Q2x!#4U-b!#4U'!sI$!tk&!y5&Q2{!#4Q-b!#4Q'!s0$<!sR<!#4M'!s>$|!#4I4!s>$}!#4E4!s>$~!#4A1b!#4AUd!#4A&30Q1B!s5%i!s,%f!s,%hfd!#4A+!sL-!sE&!}N$cO!#JzQ!#3s&cO!#>7/c!#3B$d!#J8Bc!xk-1c!sV$2S31!#3=6!sR1f!sR'!#387!sR1i!sR'3!#336!sR022!sR'4!#3-6!s~1G!sR'5!#3%6!s~13!sR'6!#3#6!s~1Q!sR'7!~z7!s~14!sR'8!~x7!s~1U!sR'9!~s7!s~15!sR':!~q7!sR16!sR';!~o7!sR17!sR'<!~m4!sO18!sO'=!~kJ!{X/!xo%!~o1!s?$c!s,'!sF09!s<$!~s%!sF$!tt&!x}&!y;'!~w-d!~w+!s0$<!sV@!~{+!t&$G!sB4O!xa&!xw'!#3'3!sB$!x;%!#3/0d!#3/Uf!#3/'>Q1B!s5%i!s,%f!s,%hff!#3/,!sL,!sE&ffe!#@JK!x{'31!zC'c!sd$!}l03!~4-!sC53!sC'i!sC64!yE'2!sC65!s`'G!sC6!}_-!sC57!s`'Q!sC68!s`'4!sC69!s`'U!sC6:!|l,!sC5;!|],!sC5<!|N,!sC+!s@%=!|?,!s@&O!|<Ge!xe%e!|C+!|<2!s?$c!s,'!sF09!s<$!|<%!sF$!tb&!wK&!#6B&!|<-e!|<+!s0$<!sV@!|<+!t&$G!sB4O!w\&!#5~&!|<4!sB$!#5B$!|<1e!|<Vg!|<+?Q1B!s5%i!s,%f!s,%hfg!|<-!sL,!sE&!|C$!|<C!xX'!#I^&e!#HK$z!sb$!xv%!#I^,f!v\$!#<i'!s5$S3@!#I^1f!sj%W!tm$!#<s,3@!sM'Z!sM-Z!sM31!#7n0!#I^$!tf$S3A!#9J+c!tM'B!#8J4!#?9$!sZ&C!sZ,f!sZ'D!sZ6i!sZ-!$;^,i!sZ'F!sZ5!#Ig$!sZ&!$:Z/!sZ&H!t66G!sZ-!$9V,G!sZ'J!t663!sZ+!t3,3!sW'K!t36Q!t3-L!t3,Q!sZ'!$0p5!#Is$!t324!sW'!$0u6U!t3-O!t3,U!sZ'!$0Q5!#Iy$!t325!sW'!$0V66!sW66!sW'!$0[5!#J#$!sW27!sW'SO!#J&6!sT28!sT'T!#5&I!#:i,3E!#4~1!sB$!zk$Q3A!#4z-f!#4z'!sI$!tq&!yS&Q3!$:x/f!#4v'!s0$<!sR<!#4r'!s>$I!#4n4!s>$L!#4j4!s>$O!#4f1f!#4fUh!#4f'UQ1B!s5%i!s,%f!s,%hfh!#4f,!sL,!sE&!}r$gO!#J,Q!#:O'B!zE'c!sk$!#:l0D!sC'f!sC6F!sC'i!sC6H!y3'2!sC6J!s`'G!sC6K!s`'3!sC6!$-g'Q!sC6!$-g&24!sC6!$-J&1U!sC6Q!|i,!sC5!$-J'6!sC6S!|A,!sC+!s@%!$-G'8!s@'!wT9!|&2!xo/!vw%!|-1!s?$c!s,'!sF09!s<$!|2%!sF$7!yP$!{^$!s@$2!sV02;!sV'!s0'<!sV@!|:+!t&$G!sB4!|>$!sB$Q!sB4!|B$!sB$!wE%!|F1h!|FVj!|F+VQ1B!s5%i!s,%f!s,%hfj!|F-!sL,!sE&ffi!#>-H!wa+i!t2%i!wh+!wa2!s?$c!s,'!sF09!s<$!wa%!sF$7!tL$!w1$!s@$2!sV02;!sV'!s0'<!sV@!wa+!t&$G!sB4!wa$!sB$Q!sB4!wa$!sB$U!sB&!wa/i!waVk!wa+WQ1B!s5%i!s,%f!s,%hfk!wa-!sL,!sE&!wh$!waAQ!}9&!#Bg&i!#AT$z!s`$!}W%!#Bg,jO!#Bg/!s5$S3X!#Bg1j!sj%W!tk$!#Bg-X!sM'Z!sM-Z!sM3!#<G1!#Bg$!tf$S3Y!#>,+c!tM%!#<x4!#7p$!sW&Z!sW,f!sW<i!sW-[!sW,i!sW;!#B^$!sW&\!#=W+2!t0<G!sW-]!t0,G!t0<3!sW+!t,,3!t,<Q!t,-^!t,,Q!t,<4!t,64!t,<U!t,-_!t,,U!t,<5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'O2!s$9Q!#4Y-!#5e,3[!#4U1!sB$!zD$Q3Y!#4Q-j!#4Q'!sI$!tk&!y5&Q3\!#4M-j!#4M'!s0$<!sR<!#4I'!s>$]!#4E4!s>$^!#4A4!s>$_!#4=1j!#4=Ul!#4='`Q1B!s5%i!s,%f!s,%hfl!#4=,!sL,!sE&!}N$kO!#B@P!wQ+!#5U-!}P%!wU1!t1$c!s,'k!#9+0l!wY+!sF$7!tw$!w,$!s@$2!sV02;!sV'!s0'<!sV@!wa+!t&$G!sB4!we$!sB$Q!sB4!wi$!sB$U!sB&!wm/l!wmVn!wm+aQ1B!s5%i!s,%f!s,%hfn!wm-!sL,!sE&ffm!#9+F!w?+m!w8%m!wF+!w?/m!w?+!sF$7!t&$!vg$!s@$2!sV02;!sV'!s0'<!sV@!w?+!t&$G!sB4!w?$!sB$Q!sB4!w?$!sB$U!sB&!w?/m!w?Vo!w?+bQ1B!s5%i!s,%f!s,%hfo!w?-!sL,!sE&!wF$!w??Q!#=C1m!#<0$z!s^$!#=C3nO!#=C/!s5$S3c!#=C1n!sj%W!ti$!#=C-c!sM'Z!sM-Z!sM3!#=C7!tf$S3!$EL,c!tM%!#=C:!sW&!$Dv,f!sW<i!sW-!$DH,i!sW;!#=C$!sW&g!#8W+2!t0<G!sW-h!t0,G!t0<3!sW+!t,,3!t,<Q!t,-i!t,,Q!t,<4!t,64!t,<U!t,-j!t,,U!t,<5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'O!#8m7!#=C1!#5A,3f!#8l1!sB$!zD$Q3!$FH,9!s8$!#4O$!sI$!tk&!y5&Q3g!#4K-n!#4K'!s0$<!sR<!#4G'!s>$h!#4C4!s>$i!#4?4!s>$j!#4;1n!#4;Up!#4;'kQ1B!s5%i!s,%f!s,%hfp!#4;,!sL,!sE&!}N$o!y]%l!#=FT?!#5%$c!s,'n!#8e0p!w<+!t;$7!tZ$!vh$!s@$2!tH$!w@-p!w@+!s0$<!sV@!wD+!t&$G!sB4!wH$!sB$Q!sB4!wL$!sB$U!sB&!wP/p!wPVr!wP+mQ1B!s5%i!s,%f!s,%hfr!wP-!sL,!sE&ffq!#8eD!vu%q!vu+q!vu%q!vE'!s@$!vL$!vu/q!vu+!s0$<!sV@!vu+!t&$G!sB4!vu$!sB$Q!sB4!vu$!sB$U!sB&!vu/q!vuVs!vu+nQ1B!s5%i!s,%f!s,%hfs!vu-!sL,!sE&!v|$!vu=Q!#<Z1q!#;G$z!s\$!#<Z3rO!#<Z/!s5$S3o!#<Z1r!sj%W!tg$!#<Z-o!sM'Z!sM-Z!sM3!#<Z7!tf$S3p!#88+c!tM%!#<Z:q!#6a/!u}&!#<W;!t,&q!sW,i!sW;!#<W$!sW&r!#7k+2!t0<G!sW-s!t0,G!t0<3!u7523!t,<Q!t,-t!t,,Q!t,<4!t,64!t,<U!t,-u!t,,U!t,<5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'!#7|6O!#<W2!#4r,3q!#<W1!sB$!zA$Q3p!#8A-r!#4J'!sI$!tk&!y5&Q3r!#4F-r!#4F'!s0$<!sR<!#4B'!s>$s!#4>4!s>$t!#4:4!s>$u!#461r!#46Ut!#46'vQ1B!s5%i!s,%f!s,%hft!#46,!sL,!sE&!}K$sO!#RtT9fs!vq+s!vq%s!vE'!s@$!}/%!vu-t!vu+!s0$!u3$!sV%!s6$!s]$!vy5!tt$G!sB4!v}$!sB$Q!sB4!w%$!sB$U!sB&!w,/t!w,Vv!w,+wQ1B!s5%i!s,%f!s,%hfv!w,-!sL,!sE&ffu!#8=B!vC%u!vC+!s0$<!s^$!vC$!s6$!vJ$!vC5u!vC%t!vC7!sB$Q!sB4!vC$!sB$U!sB&!vC/u!vCVw!vC+xQ1B!s5%i!s,%f!s,%hfw!vC-!sL,!sE&!vJ$!vC;Q!#;X1u!#:E$z!sZ$!#;X3vO!#;X/!s5$S3y!#;X1v!sj%W!te$!#;X-y!sM'Z!sM-Z!sM3!#;X7!tf$S3!$Lh,c!tM%!#;X:uO!#;X1!sT;i!t,-!$M>+!zF%!#;X<!sW&!$M>+22!t0<G!sW-!$Lh,G!t0<3!u7523!t,<Q!t,-!$Lh,Q!t,<4!t,64!t,<U!t,,40!t,,U!t,<5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'!#7&8!#;X1!#4>,3!$LS0?!sB%!zA$Q3!$N3,9!s8$!#7e$!sI$!tk&!y5&Q3|!#7a-v!#4D'!s0$<!sR<!#4@'!s>$}!#4<4!s>$~!#484vO1Q40!#441v!#44Ux!#44&41Q1B!s5%i!s,%f!s,%hfx!#44+!sL-!sE&!}K$wO!#;XS2;fw!vE+!s0$<!sm$!vE$!s6$!}/%!vI4!tD$G!sR$!vM4!sB$Q!sB4!vQ$!sB$U!sB&!vU/x!vUVz!vU+2Q1B!s5%i!s,%f!s,%hfz!vU-!sL,!sE&ffy!#7c@!ui/y!ui%x!ui7!sB$Q!sB4!ui$!sB$U!sB&!ui/y!uiV{!ui+3Q1B!s5%i!s,%f!s,%hf{!ui-!sL,!sE&!up$!ui9Q!#:L1y!#99$z!sX$!#:L3zO!#:L/!s5$S44!#:L1z!sj%W!tc$!#9},44!sM'Z!sM-Z!sM3!#:L7!tf$S45!#:L-zO!#:L=yO!#:L1!sT;i!t,-6!#:L-!sW:!#:L$!sW&7!#:L-!t0;G!sW-8!#:L-!t0;3!u7523!t,<Q!t,-9!#:L-!t,;4!t,64!t,<U!t,-:!#:L-!t,;5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'!#5v8!#:L1!#3b,46!#:L1!sB$!zA$Q45!#:L-z!#:L'!sI$!tk&!y5&Q47!#:L-z!#7,'!s0$<!sR<!#4>'!s>$8!#4:4!s>$9!#464!s>$:!#421z!#42U|!#42';Q1B!s5%i!s,%f!s,%hf|!#42,!sL,!sE&!}K${O1!#ztV!uq${O1!|B'!uu4!t0$Q!t,$!uy4!sB$U!sB&!u}/|!u}V~!u}+<Q1B!s5%i!s,%f!s,%hf~!u}-!sL,!sE&ff}!#71>!uK/}!uK%|!uK7!sB$U!sB&!uK/}!uKUp+01@!uN+=Q1B!s8+i!s0+f!s0+h!s0&!uZ+!sX0!sN,!ug$!u`7Q!#9i1}!#8V$z!sV$!#9i3~O!#9i/!s5$S4>!#9i1~!sj%W!tj'!#9l->!sP'Z!sP-Z!sP6!#9o7!tl$S4?!#9o-~O!#9o=}O!#9o1!sT;i!t,-@!#9o-!sW:!#9o$!sW&A!#9o-!t0;G!sW-B!#9o-!t0;3!u7523!t,<Q!t,-!$T5,Q!t,<4!t,64!t,<U!t,-D!#9o-!t,;5!t,65!sT<6!sT66!sT<7!sT67!sT,!sQ/8!sQ68!sQ'!#5A8!#9o1!#3],4@!#9o1!sB$!zA$Q4?!#9o-~!#9o'!sI$!tk&!y5&Q4A!#9o-~!#9o'!s0$<!sR<!#6|'!s>$B!#6x4!s>$C!#4O4!s>$D!#4K1~!#4KXA!#4K'E!#3q%A!#4K'A!#3{'A!#4K'A!#4K,!sX0!sN,fQ1[!~`'!#:/UOQ1Q!#5?'!{V%!ux3!t9+U!t6'!v&0!uN-!v,SC!v,+F!uS&C!v,+C!u]+C!v,+C!v,-!sX0f!s01B!#7U<!uN2B!uN+A!uN7B!uNYD!uN+G!tt&D!uN+D!tt+D!uN+D!uN-!sX0f!s01C!uN7Q!#9{0!uv'1Q1z!sZ'!#:%2!s>'!#:++!s8+S4H!#:/0!s@'!#:2&D!#:21H!sS'Z!sS1Z!sS6!#:56!t~+S4!$bC,c!t_+!#:;9!s]+!#:>,!sZ?i!t91!%u#,i!s]>22!s]1K!#:J,!t<?G!s]1!$c_,G!t<?3!uO823!t9?Q!t91M!#:\,!t9?4!t994!t9?U!t91N!#:h,!t9?5!t995!sZ?6!sZ96!sZ?7!sZ97!sZ0!sW/8!sW98!sW-!#6=8!#;'0!sU&!#4f,4J!#;10!sH+!{='Q4!$cx,9!s;'2:!s3-1!u-,!z',Q4K!#;C,!s^-!s3-<!s^B!#;O&!sA+L!#;R3!sA+M!#8[7!sA$N!#6+4C!#6+XE!#6+'O!#5R%E!vl+E!#5R'E!#6+'E!#6+,!sX0!sN,!#3$&DO!#;[W!u_'DO1!{B-!uf4E!ufYG!uf+P!u4&G!uf+G!u>+G!uf+G!uf-!sX0f!s01F!ua7g01::S4Q!#8n$!u++y!|L'yf0!s>&G!#8w9!&UZ%!#8w,!s8$S4RO2S4S!v0&!#8z'G!#8z,H!#8z1R!sS'Z!sS1Z!sS6!#8z:F!#4'$T!#8z1!tb&UO3S4VQ!#9$:F!#9$5!s`&WO3S4XQ!#9-:!tE&Y!#9-1!sc&ZO3S4[Q!#94:!sc&\!#941!sc&]O3S4^Q!#9::!sc&_!#9:1!sc&`O3S4aQ!#9@:F!#9@5!s`&bO3S4cQ!#9F:!tE&d!#9F1!sc&eO3S4fQ!#9L:F!#9L5!s`&gO3S4hQ!#9R:!tE&i!#9R1!sc&jO3S4kQ!#9X:F!#9X5!s`&lO3S4mQ!#9^:F!#9^5!s`&nO3S4oQ!#9d:F!#9d5!s`&pO3S4q!s]18!s]98!s]-r!#9mL!#3?04YO4S4sQ!#9p1!sK$!|3'Q4TO4S4tQ!#9s-G!#9s-!sU$!u=/u!zm,Q4\O4S4vQ!#9y-G!#9y-G!#9y'!sd&w!sd4xQ!#:#4!sD$_O4S4yQ!#:&4!sD$dO4S4zQ!#:,4!sD$i!#7E4G!#7E'S4{!#7HOI!#7H'|!#6n%I!w/+I!#6n'I!#7H'IO1O6S4}!#7K%!s[0!sQ,!#43&H!#:38S4~!x[1S50O2S51O2S5!s7$i221p!s[$2Q4Q!&Du$:XS53!#6m%E!#6L$!&l:'!#8@&FO1!#82-S54Q12Q!#7a&f!#7T6!t?'31z!t?$3!t?%Q53!#7T%!t:/!sv1Q!t^+GO!#8Y7S55Q!#8\,f!#8O651!uz%!tK0!|:/E!yt$56!tQ0!t#1!t{,!tW&!t43S57!vI$2Q!#9%$!#8M$!#7n$!#77$!#6X$!#5|$!#5E$!#4i$!#42$!#3V$!~z%!~F'f0Q!}w@5!#?c'!uQ6!#@P'O2S58!uQ6!u#2!t@+!&4>%!u1a!v~0F!tS%9!uD$S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO!zr$B!u_Hi!u_-C!u_J!vC0!tn&D!ur$S5EQ!v,/ZO3Q!tWJG!tW-F!tWE!t7-!uA0!t]&G!tJ$S5HQ!wN+!tc+`O3Q!vC%!tgG!#=A$!tg&I!tgK!tG4!u]0!ts&J!tZ$S5K!tm0bO3Q5!&uY,!vXDQ!to-L!toW!tO-!uk0!tu&M!tb$S5N!tu0eO3Q5!&y$/!vhD4!tw-O!tw]!tW-!uy0!t}&P!tj$S5Q!t}0gO3Q5>!t}1!vxDU!u#-R!u#c!t_-!v/0!u,&S!tr$S5T!u,0jO3Q5=!u,3!w0D5!u/-U!u/i!tg-!v=0!u5&V!tz$S5W!u50lO3Q5<!u55!u7D6!u7-X!u7o!to-!vK0!u=&Y!u&$S5Z!u=0nO3Q5;!u=7!u?9g01;jS5[g01=9S5\!y`-1S5]Q5[!uFr!t~-!v`0!uL&^!u9$S5_!u<<S5`!t:$s!s+$t!s+$v!s+$x!s+$y!s+$!#C{9f0O4Q!#Ak2!s$'i241a!v8$4Q4QQ5[Q5\!#4b,1S5a!v-<!tcG!#Ex4!t]$!#Et8!wQ+!#Il$4S5b!u/$S5c!u27!u,4G!u,-d!u,Z!#H?4!u#2!#H;-!vJ+!u#+eQ5cO2S5f!t}Fi!t}-g!t}B!#L<;!tl'!u@G!vC,!t~+hQ!tyHf!ty-i!ty[!uk,!tM+j!u195h!s+$e!s+$bQ!#K]C!#Jq@f2!#]qJ!un0!#QZ$EO1!~o{5_Q!~u1f0O2S5kQ4pO3Q5:!tr9!#R<$!vX~!vX-!xj,!#NK9!t_%S5l!tr3!vh12!vhX!v8%5kQ4]!#I-$!vsX!x6&!#6j%m!v{;S5nO!v~:!#UV/!#U=-!~x-!#U++!#Tx-!sG$!v;B!#Vq$!v;B!v%,!&ZI%!vF5!uc&2!uc-o!vX%!uP7!#XG;!#5D-!uk8!t1-!usA!sO0!u{<1r!u6$!#eL/!#T<&!#e>7!uR$!#e>/!ud&pO2S5!#Nb&!#Sc'F!#Sc,G!#R2-r!v'$p!sV-Z!sV-Z!sV4s!wQ0!#BB%!x&'!#e<1!t`$!#q1-58Q5!%\R/5CQ5G!#qS52!sw,5!&;i/5FQ5!%[P/5IQ5!%ZT/5LQ5!%YX/5OQ5!&ah/5RQ5!&`M/5UQ5Y!s70XQ5^!te67!te-mO!#r~&56Q59!#Ts<S5!|M+!#8^&F!#8^'FO1Q5gO4S5uQ!zN2F!zN+!s0,E!#8~$!#_8&!zY%F!#_v-!sR$!~I,!z<,!vs-4S5wQ!zr/F!#_z-F!#_z'!sh@!#<K6!uD$dO4S5!#A+6!sD$aO4S5!#C%6!sD$]O4S5{!#`%2!uJ$!#`%$5|!#`%OH!s`%2S5}!#8#%H!wA+H!#81'!s0$h!s0&O6S5~!#8\$!s[1!sQ+!#8\'G!#8\8S60O2S61O2S62O2S63O2S64O2S65O2S66O2S67O2S68O2S69O2fYQ1rQ5rQ69Q5q!#K'%!}c+!s3$!}U&f0O!#^b10123g01>GS6:!sZ0g01?\g01@<S6;O1g01@hQ!s0&AHQ16f1O2g01AfQ16!s<$BDg01BhS6<!s8'CSS6=g01D2S6>Q6>g01DRS6?g01E2Q!sN&Q6=Q!sD$Q!s?%VS6@!sB:F:S6A!tj%FeS6B!uQ$8!tU$GHg01Go!s8$KO2S6CO4g01HRS6DO7Q!sy9Q!st$Q6Cg01I2g01IY!s6$!t#%X!t#$J<!'^3$3O4Q6DO7O7S6Eg01JZQ6>O1Q6EO8g01K<!t/,?!s_$K^f0f2g01LPg01LjS6Fg01MJS6G!$-s$!s6%jf0f2O2Q6GO3dg01NV!uL%f!tA$i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!xF$8S6H!sr$!'?_,!'Sj0!'hH$Af!'S`&!z?%pB1!sc$If0!yB,fxO2i297__arith!t=$9O2!#8n+fVf0O1O6i2:1C!tN$:!zT$sQ68Q5p!zT'Z!zT<Z!zT2Q6:!sU-6HQ!t_%!sM'fwO2!tT,!#9l&fR!tT%!tO-tQ67fM!s1$uQ66g01O5S6J!#6M:!#Jo'fIf]O6!s^$vQ65fE!s1$wQ64fA!s1$xQ63f=!s1$yQ62Q!sz&!#4|-!#Mc'f9fy!ss&zQ61!sR'!#52-!#P>'f5fx!sR&{Q60!sR'!#5@-!#Sr'f1fwO6Q5|f1!vd$!#54@!#4HA!#4E+!#4C,!#Fy`!#Fv+!sy+!#7$OJO!#7$%6K!t-&J!wj+J!t-+!s0$h!s0&!$$M&!sX1!sN+!#6}'I!#6}2f!tZBK!tZ+L!t$&K!tZ+K!t2+K!tZ+K!tZ-!sX0f!s01J!tU%!t?&1!t?,L!t?+M!se&L!t?+L!se+L!t?+L!t?'1Q!sX1f!s01KO1O5!wMPN!tX+N!s~&N!tX+N!s~+N!tX+N!uq-!sX0!sN+!wM+M!wM62Af3Q!t9S4!t},O!t}&!sg&O!s]+O!sg/O5g01PIS6O!v#MQ!v#+!$/C&Q!tl+Q!t'+Q!tl+Q!v#-!sX0!sN+!v#+P!v#1f5Q1rQ2Af5!tL,P!tL+Q!sr&P!tL+P!s|+P!tL+P!tL'5Q!sX1!sN+!tL+O!tL%f1g01PcS6R!sZ=!sW+p+01Ef0fhO8O4O4i2;2PA!u4$;i2<2H!#8U$<!'{O$n20010!s#$12!s/&i2=1H!sK$=!uk&!sQ$i2>1x!sV112>!sV$?1epB212?i2@2L0!s\$@O4!s$7!$1<+EO1O1g01R!$7h&O!$/U,!sC'SM!sC-7!sC2T!#Ge'!$1V,!sC'V2S6S!sF-i!sF2WD!sC-G!sC2XV!sC-Q!sC2Yg!sC-U!sC2[8!u#-1Q16Q5\!#g{,!#B|$\IS6T!s<0!sS/5!sS-Q6T!s70!sN+]!sB%!#f],!sj04!sj34!sN6a!sj&Q!sj93!sj33!sN6d!sj&G!sB6g!sB&i!sB6i!sB&f!sB4g01][!#}y,!vQ%^c!s90!$8O,E!w@&_o!s4'!$9A,!sC'a?!sC-z!sC2bO!sC+i2A3PRV!{$$Ai2B2FB!s2$B!|=21!|=,!|8%i2C2FD!s2$C!sR+1!sR;D2FL!s2$D!sREE2S!tR%E!sREF2P!sR%F!sREG3WIN!s3$G!sSEH2H!uS%H!sREI4LENS!s4$I!sT'1!sT<J2PM!s2$J!t$EK2M!s~%K!sREL4CORE!s4$L!tT=Q1seQ1rQ1tQ1u!'M3$caS6UfYfXO2!s7%dhS6V!'M}$2Q2?!#GG$g01enS6Wf!'_m12?g01gJS6XfZO1!s;%!#IT$4fZQ!'DE%2fPQ6Uf[fZ!#?G$6V!'4L$2Q2Z!#HN%6W!'&3'!t$'ZQ6Xf]!s{1rQ6Uf]Q1[!'6S$S6Y!sv&]!sv&^!sv,^!sv2^Q6Xf^!sv02]!#KL'!sX&O2Q1A!sd+XO2O2f3!vn%!#@:F!&vN&Bf`!|y$hSS6ZQ6W!s<-Q!&mG/O4Q!sG5!&v^-O4Q!&w#'12Q16!#H2%1Af1g01i`S6[Q!&jz$g01j=S6\!&Ug$!#M_/2!sb1:Q2:f1Q1|O2S6]!#=q$!&U7$=!sc82C!uR3Q!&xL'f_!#>o$O2!#H}K!vI'a!su%aO1!u{&!s7-!&fw/!vD+!sG/!s,&!&kO$4!sW&!vD6Q!v?%cO1Q6\!&O6$!v:A!v0+c!v0%c!v0>!tX4!w}'!v00!v-J!wH$!&oX$!ue%!s7-!&\H/!v-+!sG/!&p9-!v-%b!v-?d!v-%d!v-Nd!v-%d!v->!tX4Q2y!y43f!uw<!w7$!&hc$!uV%!s7-!&i4$Q!&SM'!sG5!&iD-!uw%c!uw?e!uw%e!uwNe!uw%e!uw>!tX4Q!&jv+O2!#Mw,!vn'!&^/$!uD%!s7-!&V;/!ue+!sG/!&^h-!ue%d!ue-2!ue3f!ue%f!ue<2!ue4f!ue%f!ue9!u93!&`B'!w=$!ue$!{^J!t6$!&T~$!u]%!s7-!&Ay/O4S6^!sJ6!&Ub-O4S6_Q!&V-'!xk:h!v+%h!xkNh!v+%h!xk>!t[4Q3C!{d62Af3!un3^Q!u+55!u+3i!u+%i!u+<5!u+4i!u+%i!u+94Q!&P]&!&P/9!#`6%6f6!tZ3j!tZ%j!tZ<6!tZ4j!tZ%j!tZ95!w'+!&C{1fg!#WB%!ydI!t4$!&;F$!y@%!s7-!&,E/!|d+!sG/!&<#-!|d%j!y^?l!u|%l!uI%S6`!yaHl!v#%l!ya>!t[4Q3Z!#6G7f8!t,$!tH89!tH4m!tH%m!tH98Q!&:q&!&:C9!s~&:!s~4n!s~%n!s~99!uk+!&-+1fk!#[LJ!t2'!&%~$!w~%!s7-!%tI/!xG+!sG/!&&_-!xG%n!xG?p!xG%p!#3#Mp!uz%!sY&S6a!xG8!t[4Q3e!xG9<!xG%!sm4<Q!&%@&!&$j7Q!#\9E1<!%m#$B!s,$!vK%!s7-1h!s,%ifq!vl-!sG/!s,&!%pF$4!sW&!vl=s!vl%s!vlNs!vl%s!|2>!tX4!%0T%pO1!#B`2!#jA$2Af=!wp+!%w2$!uQ%!s7-!%w[$Q!%wp$!ur+!sG/!%wk-!ur%p!ur->!ur3r!ur%r!u?5S6b!s[1!uu-r!uu%!s\8cQ2C!u?4!%yK%3lO5S6dO2S6eO2f9Q1rQ6bQ6e!#`Y$6cQ6df1!$7v-!%yx$Q5[Q2Cf>!vv8f0O5!vf$4Q6R!tH;!sp%fef0fIO8Q3lQ6S!t&$6!#^K&!si$;i2M2H!#Q`$M!xf$!#Ve?N2H!#U9$N!sRC!s+$<!sLH1!sL+!#S$,!#`l$!#`g&O1!#TU$O!s+$@Q6Yef0O4i2P2HR!s:$Pi2Q2H!#VQ$Q!tE2!#b=,fO!#a>$1!+3-,ei2R3_H!#sj$Ri2S2R!#b`$Si2T2RP!s2$T!sz'!#Tu%0!v;5U3_H!{G%U!uH2!sS4!to=!ss'V3_H!#wZ$V!sSEW3_H!s3%W!sSEX2_!uU%X!sR?2!sR$Y3R!#Xo%Yi2Z3R!#XP%Zi2[2R!xx%[i2\2R!#Z>$\i2]2R!#\K$]i2^1W!s1$^i2_1!wm%_i2`2HZ!s2$`!z-Ea2D!s^%a!sREb1X!s1$bi2c2s!vZ%co").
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
  ltac2:(KReplay.run1z (kr_t_ZdNormT ()) [] "#$[/p%1p%2p%3p%4p%5p'2g01kXS10g01J<S11g00HiS12Q!s%1g00INS13O1O1S14O1S15O1S16O1S17O1S18O1O1g00\_S19Q10Q11Q15O1O1O1pB1000g005hS1:g01l;g0000S1;Q!s6$mES1<f4f3f2g01nTS1=f1f0O2O4g0200g021BS1>f5f4g022OS1?g023]S1@Q1=f2f1O2f3f4O3Q!s8$g00SBS1Af2O1f1O2S1B!sE%f0Q1;g024iS1CQ1>f6f5Q1?!s\%f0f2O2f4f5O3O5g025nS1D!sE,1f3O2f5f6!t5'Q1Af1O!s=-O3i201HpB1120f2!uT%;jS1EQ1:!s%CE!s+'!sSG!s%;E!s%4!sA2!s2+!sn?g00[RS1FQ19Q1FO1!s-;g00]A!sY$CQ1>p+02<p+02;!vR+g0277S1Gfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5!yo%!yg$sp+028O2p+02:!tx$!xX%0ZWS1Hg005NS1I!uw$28XS1Jg0298S1K!sR%1g00QFS1Lg00HKS1M!|+$!{|&Ng00TOS1OQ1M!{a$S1Pg02:?S1Qg02:_S1RQ!s%7g02;>S1S!sm%T!s,%U!|I%O1S1VO1O2O2S1WO2S1XQ1XO3g002WS1YQ!t|$Q1JfsQ1LQ1NQ1OQ1PQ1QQ!si$!s^$ZO2S1[Q1[O3S1\Q!s\-g02;]S1]!uU&Q!t1%^Q1^O3S1_!sQ/fq!sD&`Q1`O3S1a!so111_S1bQ!sr+fpO2!sX&cQ1cO3S1d!sv0o!sD&eQ1eO3S1f!sD0nQ!u,%gQ1gO3S1h!sD/p+029!se&iQ1iO3S1j!se0l!sD&kQ1kO3S1l!sD0k!vJ4RQ!wF%O2!vQ%mQ1mO3S1n!s^0j!tc&oQ1oO3S1p!sD0i!sD&qQ1qO3S1r!sD0h!sD&sQ1sO3S1t!sD0g!sD&uQ1uO3S1v!wl2<kS1w!wl1xQ1xO3S1y!so0e!sD&zQ1zO3S1{!so2>4S1|!so1}Q1}O3S1~!sQ2?;S20!sQ021Q21O3S22!tB0b!u3%23Q23O3S24!sD0a!sD&5Q25O3S26!sD0`!sD&7Q27O3S28!sD0_!sD&9Q29O3S2:!sD0^!sD&;Q2;O3S2<!sD0]!u&&=Q2=O3S2>!sD0\!sb&?Q2?O3S2@!sD0[!sD&A!{A%:XS2Bf[O1!s=&CO3S2D!sX0Z!sA&EQ2EO3S2F!sD0Y!sD&GQ2GO3S2H!sD0X!sD&IQ1JQ2BfX!t7+JO3S2K!sS0W!sA&LQ2LO3S2M!sD0V!sD&NQ2NO3S2O!sD0U!sD&PQ2PO3S2Q!sD0T!sD&RQ2RO3S2S!sD0S!sD&TQ2TO3S2U!sD0R!sD&VQ2VO3S2W!sD0Q!sD&XQ2XO3S2Y!sD0P!sD&ZQ2ZO3S2[!sD/Q1bp+02<Q!#6k%2g02@BS2\Q12Q!s+,!#7&$2]!s,%^!#6;&O2S2_!xv&`Q2`O3S2!#4f/fI!tK&bQ2bO3S2c!tK1M!#A?/!t>%!s%2!tS&^O1S2d!tG+1S2eO1S2f!s8,!s<%g!t]&hQ2hO3S2i!ud@!tD02\!s%&14O1S2jO1S2k!t-1!ui%!#5T%2mQ2mO3S2!#4t0H!ui&oQ2oO3S2p!uiB2\Q!u=5!#8\%2rQ2rO3S2s!u=A!u1+!x#3!#<-'2tO1S2uO1S2vO1S2w!uM5x!tB&yQ2yO3S2z!uM0G!uM&{Q2{O3S2|!x8E2\Q2e!t621S2}!t6&~Q2~O3S30!t60D!t6%31Q31O3S3!#5b0C!sD&3Q33O3S34!v62!#;g,A!#;g&35Q35O3S3!#5q0A!sq&7Q37O3S3!#5q0@!sD&9Q39O3S3!#5q0?!sD&;Q3;O3S3!#5q0>!tF&=Q3=O3S3!#5q0=!sD&?Q3?O3S3!#5q0<!t$&AQ3AO3S3B!sD0;!sD&CQ3CO3S3!#5{0:!#<f3T!#<a'3EQ3EO3S3!#6809!sw&GQ3GO3S3!#6808!ty&IQ3IO3S3J!sD0!#6D%3KQ3KO3S3Lg02@gS3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3!t3$XO2S3YO2S3!s|$[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3aO2S3bO2S3cO2S3dO2S3eO2S3fO2S3gO2S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nO2S3oO2S3pO2S3qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2g01LPS49!vj$XO2Q1HQ1\Q48Q!s:&[!s:&_Q47!s:'^!s:&aQ46!s:'`!s:&dQ45!s:'c!s:&fQ44!s:'e!s:&hQ43!s:'g!s:&jQ42!s:'i!s:&lQ41!s:'k!s:&nQ40!s:'m!s:&pQ3~!s:'o!s:&rQ3}!s:'q!s:&tQ3|!s:'s!s:&vQ3{!s:'u!s:&yQ3z!s:'x!s:&{Q3y!s:'z!s:&~Q3x!s:'}!s:%22Q3w!s:&21!s:&4Q3v!s:'3!s:&6Q3u!s:'5!s:&8Q3t!s:'7!s:&:Q3s!s:'9!s:&<Q3r!s:';!s:&>Q3q!s:'=!s:&@Q3p!s:'?!s:&DQ3og02ACS4:!s?$CQ2Ag02A_S4;f[O1O4!sN$FQ3n!sb'E!sb&HQ3m!s:'G!s:&KQ3lQ!sq&JQ2IQ4;fX!sl+MQ3k!sX'L!sX&OQ3j!s:'N!s:&QQ3i!s:'P!s:&SQ3h!s:'R!s:&UQ3g!s:'T!s:&WQ3f!s:'V!s:&YQ3e!s:'!{@&2[Q3d!s:'Z!s:&aQ3c!s:'!{+&2cQ3b!s:'b!s:&iQ3a!s:'h!s:&nQ3`!s:'!zH&2pQ3_!s:'!zH&2sQ3^!s:'r!s:&zQ3]!s:'y!s:&|Q3\!s:'{!s:%30Q3[!s:'~!s:&2Q3Z!s:&3!yx&34Q3Y!s:'!yx&36Q3X!s:'!yx&38Q3W!s:'!yx&3:Q3V!s:'!yx&3<Q3U!s:'!yx&3>Q3T!s:'!yx&3@Q3S!s:'!yx&3BQ3R!s:'A!s:&DQ3Q!s:'C!s:&FQ3P!s:'!yx&3HQ3O!s:'!yx&3JQ3N!s:'I!s:&LQ3M!s:'KO2g02C3O4!s$~!s$>Q1Dg02COS4<g00[!#[Y$2CoS4=O2S4>g02DNS4?Q1:Q4=g007bQ1VO4Q4<Q4>Q!s?'Q1PQ1U!s=6MQ16O1!sY9!#B[']O1S4@O1S4A!sR>7!snDuO1S4BO1S4C!sR@4AO1S4DO1!u&<!#E50!#D1%4E!#B`%4F!t,>8!tuC12Q2j!sp'GO1!#U4'!uP>k!sT%H!u%@4CO1S4I!sJ@2wO1S4J!uqJtO1S4KO1S4L!tO%M!tOADO1S4N!uw@2dO1S4O!wfAFO1!vdG\Q!wY'!sVC8!sG%!ui?2\!zi$!sr'!v<E15O1S4P!sYI2\Q!sQH4G!sGCH!ubB4I!t\IBO!x@$Q!t>CJ!suH2v!uSGM!tiILO1S4RO1S4SO!wSJ!zd%TO1S4UO1S4VO1S4W!t;GT!u/GN!u/IAO!yVN!#5H$XO!yVL!sQG4O!tMK2\Q!v}%!s|,!|~B!tX,!wb$YO1S4Z!sf/!ujFZ!t>Q2\Q!t6%[!s^N2\Q!sV1U!t6D4WO1S4\!sW%S4]!t4J!s\$!#Zl%S4_!uJM!z]$`O1S4a!sd'b!v`J`!sU%c!s,%d!tBC!#VH+\Q!~K%S4eO!w{Q!sVI4]O!wdK\O1S4f!tRI2\Q!sQH4_!uFL^!uF/!#6G<b!uFLaO1S4g!uFM!sQG4d!sG%T!srBcO!x9K!u%0!#qw%S4hO!v'G!s_,!sV0UO4g01?\S4iQ4>O1O3!s$~!s$>Q4<Q1:Q!#u_'!s6%g02DnS4jQ1=Q1Gfs!#x4~!#x4JOsS4kp+029O2S4l!ty'!#_^+!u1+FIS4mQ!sI/!#`+,g008@S4n!sF$O2!s['06FS4o!s[-g02GnS4p!s91IGS4q!s91JbS4r!s91L>S4s!s91MYS4t!s900BcS4u!sL1O8S4v!s91PSS4w!uC0w!uf3QnS4x!sI0|!sI0Q!#rL+!sY'SNS4y!t]1W`S4z!tJ1ThS4{!s91VFS4|!s91WdS4}!sr1:<S4~!s91aeS50!s91QcS51!sr1YCS52!sL1;\S53!s91OfS54!s91=9S55!s91cFS56!t,1ZgS57!s91\LS58!s9015RS59!sL1]oS5:!s91_LS5;!s91`kS5<!s9-Q2_!sB+bJS5=!sB0g!s/'l!sK+ciS5>!sK0q!s/'x!sK+eHS5?!sK0}!sB+fhS5@!tc1hES5A!sU/!{t112<S5B!sF$S5C!{w'Q5C!sg'13\S5D!sz1ibS5E!s91k>S5F!s91lZS5G!vy1enS5H!s91j=S5I!s_1n9S5J!s91oTS5K!s900?_S5L!s90311S5M!s9&iQ1:!#6V~!#6VVQ4jQ1=g032Jg033jg035Kg036fg038Dg039dg03;Dg03<fg03>Hg03?jg03ALg03BfQ4kg01=9S5Ng00VGQ4!#s/$2Q!s7$Y>!s72Fj!s72gY!s72KL!s72i:!s72N!t43j[!s72l!sY,g01][g00o0!sJ,2BQ54!s511!s5+!#7y&5O!z`,!#7y0Q4mQ!sD/!z~-Q4n!sA$!zv+4o!sQ/4p!s40q!s40r!s40s!s40t!s40u!s40v!s40w!ti0!#7B0Q4x!sD0!#7=@Q4y!t$0z!s40{!s40|!s40}!s40~!s4/50!s401!s402!s403!s404!s405!s406!s407!s408!s409!s40:!s40;!s40<!s4/!#66&Q5=!s=0!#612Q5>!sF0!#6+2Q5?!sF0!#6#%Q5@!tJ0A!s4/!yu05B!sA$S5P!#5p+P!s/'D!sk0E!s40F!s40G!s40H!s40I!s40J!s40K!s40L!s40M!s4&!#5>~!#5>DO3eQ!$AA'4l!vV$p+02<!$AA,!~I$!~E&!sG/O3epB0120i217ds_slid!s7$1i22!s7$trm!s7$2i23Bds_pending_buf_blk!sB$3i24;ds_head!s;+4i25;ds_prev!s;+5i26=ds_window!s=+6i27;ds_sel!s|,7i28=ds_high_water!s=$8i29;ds_bi_va!t}'9i2:9!s;%buf!s9$:i2;9ds_insert!s9$;i2<:ds_matches!s:$<i2==!u_$atic_len!s=$=i2>:ds_opt!s:+>i2?:ds_sym_en!tG%?i2@;!s:&nex!t6%@i2A>ds_lit_bufsiz!w+%Ai2B8ds_depth!s8$Bi2C!vX&p_max!s;$Ci2D!s;+!tK'Di2E7!s;&!s7$Ei2F!u~$l_coun!tH%Fi2G>!s;%max_cod!tH%Gi2H=ds_d!s=1Hi2I=ds_!sT2Ii2J=!sl%tree_dl!s=$Ji2K!s=/fc!s=$Ki2L?ds_dyn_d!sV/Li2M!s?1!sX&Mi2N!s?'l!sX/Ni2O!s?1!sX&Oi2P=ds_nice!x,%!s=$Pi2Q=ds_good!s=-Qi2R!w[$trategy!s;$Ri2S8ds_leve!t<%Si2TA!x}$x_lazy!sh-Ti2UC!sA&chain_leng!w{&Ui2V>!{@'!s>-Vi2W<ds_lookahea!y8%Wi2X>!z3'_sta!zK&Xi2Y!ts&!s;,Yi2ZB!sS+availabl!w\%Zi2[=!tE'!ty,[i2\?!sY+!t]-\i2]!xz%ock!tG-]i2^!|f$ash_shif!s=%^i2_<!s='mas!};%_i2`!s<+bit!|C%`i2a!s<+!{E+ai2b8!}$%_!tQ%bi2c!zs&!v'%ci2d7!u:&!s7$di2e>!~o,!sr+ei2f9!s>+!s9$fi2g!s9$!tl,gi2h!s9%!ti+hi2i!s9%!sr+ii2j!{L$ast_flus!tk%ji2k9ds_metho!tm%ki2l:ds_gzinde!}D%li2m9!s:$!u<+mi2n7ds_wr!}B&ni2o:!#5s+!s:$oi2p>!#6/,ou!w-%pi2qC!#6G1!ty+qi2r>!sC1!s>$ri2s9!#4T%u!u_%s!$Nv~!$NvNi2t1dn0112t0001s112s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128127126125124123122121f0O1O8Q1<!ug%Q1BO4!#;v'u2g!y^%ui2v1X!s1$vi2w1!y%%wi2x1S!s1$xi2y1!#<4$yo").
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
