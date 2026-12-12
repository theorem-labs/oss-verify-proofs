(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMallocRep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 10 of its 704 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Export MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.MallocP Require Export F_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import STree Malloc MallocCtrl Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#%<bC99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit6Malloc7CeilWinAceil_window_holds!t+o;!t+-I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!s@49Datatypes4bool00!t~`4Spec!u'&;ranges_freeC:!s{^7!sv%P:R!s/%Rep<WithCeiling0<ref_reservedK!uUA1C!v773iffC!s_<andb!sD<3orbC56Stdlib6ZArith6BinInt1Z3le!sC>ad!t|-!x362!sD=8positive!sKI3!sKG1!yJ83and00!uu,7Classes9MorphismsDiff_impl_subrelationC4!ul&4Bool!s'$=andb_true_!w50!sx5NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u?-_proper!sU5>!sU+_Prop@and_iff!tt+!zG=unit!zG/!tO5F!tO/!uH8!sY4@!sY1f!sS@Fr!w#,!uU$_proxy!sY?I!sY,!sc0!s\7?R!xt'!s6%=iff_!xB+!#4I8or00!yK6<or!yJ-!|Y;2le!wgD?or!wf0!ss<6leb_le!x-=list01I!t{'9micromega:ZM!s1';!s{%Proof!#6r>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'!x-,!su35eKindI!{xA!t\=4kind01!t|F5!sJF6!sJF4K!ulL!te77EnvRing5PExpr!x08!sI22!t?D3Op2!spG!vEG3!{C<6option02!x:<8B!sl&!sH6!{g-CZ!sT$Checker_soun!#=22!#?{+1!srA=!sr0!sR6!{9&4fin!#<A@1I!#@lj6mstate00I45stdpp9bitvector;definitions2bv00!ta>N02I!wRC!#Bql4aptr!uyl4meta!#53=3nat00!#D%~05rmrep!#H1f9!t/+9meta_slot!#Gk9x00!vbmarea00C3!y[%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#J1=N00C!zg&7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!{Tl7s_areas!#5CC1!#??=t!t]l6NSLOTS!~'nadd!stl8AREA_HDR!#Kv<mul!t=l9META_SIZE!t>=pow!|v`3Lib5Cells4cel!#R9b!st,7cell_at!#3}p:meta_cellsK!ulo2!tuq2wz!}Wmm_freed!swoavail!xWj8!xW$up!#VS<3nat!#T1-!sE71!}Zmupd_metaC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!vBd3Mem2wa!#4~lconc!#NT<of_n!}&b!u+'3le4!#?}~0;rregions_wf!t7~g09rmrep_ctx!t5~g0=!t5%globals!vY~g0;!t9%area!t7~ng0<!uJ&roup!t8~!t8,shadow!t8~g0:rarea_conc!#LWl!{1%!#a:-!#5<2fs!#A\l9s_!|J&!#BWlr_base!u6=sn!#9yl;round_up_pg!s{l5r_len!#5r<moduloC!#Ku63not!xzl5rkind!#QGm6r_kindK!tor3!#8uc7!|a&=!s}$_c!s4%!#5P~0;!}s%lr_lo!#C:p5!sz%!y578eq_ind_r!t@q9conc_aadd!#R8/7is_Some!#[O9x!#qU3!#Nj,length!s`83and!#\27;Zify!#g5%;rew_iff_rev!sQB9and!#gN$!sOB5mkrel!vw9!t9%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sK69SatDivModCZ_mod_nonneg!s,&!#4#;>pow_pos!sN&!#X~74True00!sj<:pow!sf9!xk,:comparison!sp>7!sL%!#l$B!#eA6!#l$:!#emD5Psatz!#g{7!sO8!sxL5!sOK7!uFN1!#h5H5!#h5D5!#HXg:!~4%_le4!#5Iqwr_in!#G;~!#G;&ctx_ex!#<Rl4mctx!#<Qm3!#J;~ing0?!u~,fram!$'r~g0C!#KP/!t?&!wAlopt!#;Oq2pw!#Aclm_prev!#[do1!tlonex!#J#l5m!#WLc!#?}4meta_word!#TD~09!#CP$rep!#lF0decide!s:0:!s:%_rel!#;D16Specif7sum!$6W%!#<L66!#CF$!sB87f_equa!#^Ld4Step8rw!#b|$!sud5Image5pseg!#OKl7a_checkC!#w5?;bv_unsign!#bTa1P3Rnd9rr_secre!#m<ma!|Uq8a_nslot!w0m<get_!|W$rec!#4;o5!#>Bqzeros!{di>!{d'!#9i%!#EZ14Znat5Nat2Z9i!#G5&!#CGJ4!#BL=3Pol01!$$b?3!#CZH!#M6B7!#M6%!sMB8or!#M1&!#3y6iff_sym!v>>7inj!$73?7div_mod!#rw<div!sC<=mod_pos_b!$,H5!#Jp82K!#K~<1!yUd9LiaTuning9zify_done!#I$M3!$1EE7!#H}D7!#NZ75False!#uok:!|0%siz!#Brl8aptr_eq!$G-<!$$;&!~Frwrite!v7j5c!v2d!#543=!v7'!$C41!#>[1sy!$Dx=bool02!|w=!w=?7eqb_neq!sG,N!sG+Nat1N!sd1!sC28!u/'!tk=prod!}6b!vS4@!#:Z-_upd!to<!yl&!#]@8or!$6u=!u/%0!#_U;trans!#4n@neg!#4n$!sM+5!~3$8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA34of_N!#7X73N!#7V<!sG+!#;7-!vK:1!#T7~0=!#H='!u]$!#5?7proj2!x[<!{2+!#S-~?!tu,!#?&$!#<W@9not!#<X%!#tK~<rwr_in_oth!$AQ7!#c2/eq_iff!#X9lghdr!#X9m8s!#wu~!#wu&>r!t3$!z-+!#m&~;!t:&conc!#y0~0:!uK,!#6pp;lr_lo!w^%!u8~g0@!w]-!|n&!~g69False_in!#UX~g0?r!#~+$!y;'!#||l!s~%!|Cn:get!$$&~!$$&&A!v1/!#`Fd3Lib5Frame3ivl!sqj5munch!sskwmon!#wpq6W_high!xkms!$io'!twq?!tw%_disjoint!vrj=!sv'_from!s{jB!#Ij'transpor!#7{~g04RCTX!#4,~0?rctx_head!#`Ai3Arr6u64ar!#j>q7actives!|5rusage!umi5u8!ult:unmap_seq!uor8bounces!s}r>ctx_tail!yen@!ye%!}&-!#=F'5Lists7ListDef3seq!#Eo'!sA%4List!#y2&!sE$!sa:ma!$Uel6!zi%!tY?!t=o5!{&$!w1h?!{%$!w0-!y3p2b8!ukl9!|#+!syl7!{y&!#6o~06RMLOCK!#J&~0;RNEED_LOCKS!#k=o!$L:~g0:RPAGE!$ZI$!t6~08RGOT_SSP!uD~g0:RSSP_GUARD!z``!#sF$8rr_guar!$Dml6g!$U7$!#[2;la!$F'm<g_!#5k$_idx!#4YdMem5wr_a!#MEl7cellva!%3]n9cell_rea!$ELl!tt+1!vbh8bytes_a!#WA~g0;!#O6,!u,d!#HW$?!xk$!#:Fi!#IV,!v-'!t$,".
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.P Require Export Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Definition RCTX : Z := 0x5edd0.
Definition RMLOCK : Z := 0x5edc8.
Definition RLIBC : Z := 0x5ed58.
Definition RNEED_LOCKS : Z := 0x5ed5b.
Definition RPAGE_SIZE : Z := 0x5ed88.
Definition RAUXV_CELL : Z := 0x5ed60.
Definition RSIZE_CLASSES : Z := 0x13ac6.
Definition RDEBRUIJN : Z := 0x13aa6.
Definition RSMALL_CNT : Z := 0x13b26.
Definition RMED_CNT : Z := 0x13b41.
Definition RGOT_SSP : Z := 0x2d758.
Definition RSSP_GUARD : Z := 0x5ed38.
Definition RATP : Z := 0x3ead0.
Definition RERRNO : Z := 0x3ea2c.

Definition rget_meta_entry : Z := 0x24b28.
Definition rmalloc_entry : Z := 0x252e8.
Definition rfree_entry : Z := 0x2495c.
Definition ralloc_meta_entry : Z := 0x25010.
Definition ralloc_slot_entry : Z := 0x25658.
Definition renframe_entry : Z := 0x25efc.
Definition rnontrivial_free_entry : Z := 0x24c38.
Definition rmmap_entry : Z := 0x261c8.
Definition rmunmap_entry : Z := 0x262fc.
Definition rmprotect_entry : Z := 0x262b4.
Definition rlock_entry : Z := 0x2c158.
Definition runlock_entry : Z := 0x2c3e0.

Definition ref_reserved : list (Z * Z) := [(0x10000, 0x6000); (0x16000, 0x17000); (0x2d000, 0x1000); (0x2e000, 0x32000)].

Lemma reservedZ_ref : reservedZ psegs = ref_reserved.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). vm_compute. reflexivity. Qed.

Lemma ref_find_segment_none : forall z n, 1 <= n -> (z + n <= 0x10000 \/ 0x60000 <= z) ->
  find_segment psegs z n = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros z n Hn Hz. unfold psegs. rewrite ReproOSegs.rosegs_eq. cbn [find_segment].
  replace (Z.of_N (seg_base ReproOSegs.roseg0)) with 65536%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size ReproOSegs.roseg0)) with 24576%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base ReproOSegs.roseg1)) with 90112%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size ReproOSegs.roseg1)) with 94208%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base ReproOSegs.roseg2)) with 184320%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size ReproOSegs.roseg2)) with 4096%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base ReproOSegs.roseg3)) with 188416%Z by (vm_compute; reflexivity).
  replace (Z.of_N (seg_size ReproOSegs.roseg3)) with 204800%Z by (vm_compute; reflexivity).
  destruct (Z.leb_spec0 65536 z); destruct (Z.leb_spec0 (z + n) (65536 + 24576)); cbn [andb]; try lia.
  all: destruct (Z.leb_spec0 90112 z); destruct (Z.leb_spec0 (z + n) (90112 + 94208)); cbn [andb]; try lia.
  all: destruct (Z.leb_spec0 184320 z); destruct (Z.leb_spec0 (z + n) (184320 + 4096)); cbn [andb]; try lia.
  all: destruct (Z.leb_spec0 188416 z); destruct (Z.leb_spec0 (z + n) (188416 + 204800)); cbn [andb]; try lia.
  all: reflexivity.
Qed.

Lemma ref_ro_addr_false : forall x : word,
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> ro_addr psegs x = false.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x Hx. unfold ro_addr. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_memory_read_none : forall (x : word) n,
  (1 <= Z.of_N n)%Z -> (bv_unsigned x + Z.of_N n <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> memory_read psegs x n = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x n Hn Hx. unfold memory_read. rewrite ref_find_segment_none by lia. reflexivity. Qed.

Lemma ref_wview_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> wview psegs m x = m x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m x Hx. unfold wview. destruct (m x); [reflexivity|]. rewrite ref_find_segment_none by lia. reflexivity.
Qed.

Lemma ref_seg_rom_none : forall (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> seg_rom psegs x = None.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros x Hx. unfold seg_rom. rewrite ref_memory_read_none by (cbn; lia). reflexivity. Qed.

Lemma ref_mrd_overlay : forall m (x : word),
  (bv_unsigned x + 1 <= 0x10000 \/ 0x60000 <= bv_unsigned x)%Z -> mrd psegs m x = m x.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m x Hx. unfold mrd. destruct (m x); [reflexivity|]. apply ref_seg_rom_none. exact Hx. Qed.

Definition rsec (d v : Z) : Z := if d =? 0 then v else v + bv_unsigned rr_secret.

Definition rctx_head_cells (st : mstate) : list cell :=
  let c := ctx st in
  [C8 (wz (rsec (c_init_done c) (c_secret c))); C4 (wz (c_init_done c)); C4 (wz (c_mmap_counter c));
   C8 (pw st (c_free_meta_head c)); C8 (pw st (c_avail_meta c));
   C8 (wz (c_avail_meta_count c)); C8 (wz (c_avail_meta_area_count c)); C8 (wz (c_meta_alloc_shift c));
   C8 (pw st (c_meta_area_head c)); C8 (pw st (c_meta_area_tail c)); C8 (pw st (c_avail_meta_areas c))].

Section MREP.
Variable st : mstate.
Variable m : word -> option byte.

Definition rmrep_ctx : Prop :=
  rw_cells psegs m RCTX (rctx_head_cells st)
  /\ u64arr psegs m (RCTX + 80) (actives st)
  /\ u64arr psegs m (RCTX + 464) (usages st)
  /\ u8arr psegs m (RCTX + 848) (unmap_seqs st)
  /\ u8arr psegs m (RCTX + 880) (bouncess st)
  /\ rw_cells psegs m (RCTX + 912) (ctx_tail_cells st).

Definition rmrep_globals : Prop :=
  rw_cells psegs m RMLOCK [C4 (wz 0)]
  /\ rw_cells psegs m RNEED_LOCKS [C1 (b8 0)]
  /\ rw_cells psegs m RPAGE_SIZE [C8 (wz 4096)]
  /\ rw_cells psegs m RGOT_SSP [C8 (wz RSSP_GUARD)]
  /\ rw_cells psegs m RSSP_GUARD [C8 rr_guard].

Definition rarea_rep (a : aptr) (ar : area) : Prop :=
  rw_cells psegs m (conc st a) [C8 (wz (a_check ar + bv_unsigned rr_secret)); C8 (pw st (a_next ar)); C4 (wz (a_nslots ar)); C4 (wz 0)]
  /\ (forall k, 0 <= k < NSLOTS ->
        rw_cells psegs m (conc st a + AREA_HDR + META_SIZE * k)
                 (meta_cells st (get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k)))))
  /\ rw_cells psegs m (conc st a + 4064) [CB 32 (zeros 32)].
Definition rmrep_areas : Prop :=
  forall a ar, (s_areas st) !! a = Some ar -> rarea_rep a ar.

Definition rgroup_rep (b : aptr) (gh : ghdr) : Prop :=
  exists w8 : byte,
    rw_cells psegs m (conc st b) [C8 (pw st (g_meta gh)); C1 w8]
    /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Definition rmrep_groups : Prop :=
  forall b gh, (s_groups st) !! b = Some gh -> rgroup_rep b gh.

Definition rshadow_rep (rid : N) (r : region) : Prop :=
  wr_at psegs m (r_base r) (round_up_pg (r_len r))
  /\ forall o v, 0 <= o < round_up_pg (r_len r) ->
       cell_read (get_shadow st rid) o = Known v ->
       bytes_at psegs m (r_base r + o) [b8 v] /\ 0 <= v < 256.
Definition rmrep_shadow : Prop :=
  forall rid r, (s_regions st) !! rid = Some r -> r_kind r = RKGroup -> rshadow_rep rid r.

Definition rregions_wf : Prop :=
  s_reserved st = ref_reserved
  /\ (forall rid r, (s_regions st) !! rid = Some r ->
        0 < r_base r /\ r_base r mod 4096 = 0 /\ 0 <= r_len r
        /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling
        /\ ranges_free ref_reserved (r_base r) (round_up_pg (r_len r)) = true)
  /\ (forall rid1 r1 rid2 r2, (s_regions st) !! rid1 = Some r1 -> (s_regions st) !! rid2 = Some r2 -> rid1 <> rid2 ->
        r_base r1 + round_up_pg (r_len r1) <= lr_lo r2 \/ r_base r2 + round_up_pg (r_len r2) <= lr_lo r1)

  /\ (forall a ar, (s_areas st) !! a = Some ar ->
        exists r, (s_regions st) !! (fst a) = Some r /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0
                  /\ r_kind r <> RKGroup /\ lr_lo r <= r_base r + snd a)
  /\ (forall b gh, (s_groups st) !! b = Some gh ->
        exists r, (s_regions st) !! (fst b) = Some r /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0).

Definition rmrep : Prop :=
  rregions_wf /\ rmrep_ctx /\ rmrep_globals /\ rmrep_areas /\ rmrep_groups /\ rmrep_shadow.

End MREP.

Definition rmrep_W (st : mstate) : list (Z * Z) :=
  (RCTX, RCTX + 928)
  :: map (fun kr : N * region => (r_base (snd kr), r_base (snd kr) + round_up_pg (r_len (snd kr)))) (map_to_list (s_regions st)).

Lemma rmrep_shadow_read : forall st m rid r o v,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o < round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v ->
  ov_read_bytes psegs m (wa (r_base r + o)) 1 = Some [b8 v] /\ 0 <= v < 256.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r o v (WF & _ & _ & _ & _ & SH) Hr Hk Ho Hc.
  destruct (SH rid r Hr Hk) as [HW HB]. destruct (HB o v Ho Hc) as [Hm Hv]. split; [|exact Hv].
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read psegs m _ [b8 v] 0 1 Hm); [lia|cbn; lia].
Qed.

Lemma rmrep_shadow_read2 : forall st m rid r o v0 v1,
  rmrep st m -> (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  0 <= o -> o + 2 <= round_up_pg (r_len r) ->
  cell_read (get_shadow st rid) o = Known v0 ->
  cell_read (get_shadow st rid) (o + 1) = Known v1 ->
  ov_read_bytes psegs m (wa (r_base r + o)) 2 = Some [b8 v0; b8 v1] /\ 0 <= v0 < 256 /\ 0 <= v1 < 256.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid r o v0 v1 MR Hr Hk Ho Ho2 H0 H1.
  pose proof MR as (WF & _ & _ & _ & _ & SH).
  destruct (SH rid r Hr Hk) as [HW HB].
  destruct (HB o v0 ltac:(lia) H0) as [B0 V0]. destruct (HB (o + 1) v1 ltac:(lia) H1) as [B1 V1].
  split; [|split; assumption].
  assert (B : bytes_at psegs m (r_base r + o) ([b8 v0] ++ [b8 v1])).
  { apply bytes_at_app. split; [exact B0|]. cbn [length Z.of_nat Pos.of_succ_nat].
    replace (r_base r + o + 1) with (r_base r + (o + 1)) by lia. exact B1. }
  rewrite <- (Z.add_0_r (r_base r + o)). apply (bytes_at_read psegs m _ _ 0 2 B); [lia|cbn; lia].
Qed.

Definition rsize_classes_bytes : list byte :=
  Eval vm_compute in (match image_bytes psegs RSIZE_CLASSES 96 with Some bs => bs | None => [] end).

Lemma rsize_classes_ro : forall m, mem_inv psegs m -> ro_cells psegs m RSIZE_CLASSES [CB 96 rsize_classes_bytes].
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros m MI. apply (ro_cells_image psegs m); [exact MI | vm_compute; reflexivity | unfold RSIZE_CLASSES; lia | unfold RSIZE_CLASSES; cbn; lia]. Qed.

Lemma rsize_classes_read : forall m sc, mem_inv psegs m -> 0 <= sc < 48 ->
  ov_read_bytes psegs m (wa (RSIZE_CLASSES + 2 * sc)) 2 = Some (le2 (wz (size_class sc))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m sc MI Hsc.
  destruct (rsize_classes_ro m MI) as [_ B]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite (bytes_at_read psegs m RSIZE_CLASSES rsize_classes_bytes (2 * sc) 2 B) by (cbn; lia).
  assert (Hn : exists n, sc = Z.of_nat n /\ (n < 48)%nat) by (exists (Z.to_nat sc); split; [lia|lia]).
  destruct Hn as (n & -> & Hn).
  replace (Z.to_nat (2 * Z.of_nat n)) with (2 * n)%nat by lia.
  Ltac solve_bytes := vm_compute; f_equal; repeat first [ reflexivity | apply f_equal2; [apply bv_eq; reflexivity|] ].
  do 48 (destruct n as [|n]; [solve_bytes |]). lia.
Qed.

Lemma rmrep_meta_chunk : forall st m g,
  rmrep st m -> meta_slot st g ->
  rw_cells psegs m (conc st g) (meta_cells st (get_meta_rec st g)).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g MR (a & ar & k & Ha & Hk & ->).
  pose proof MR as (WF & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (_ & SL & _).
  destruct WF as (_ & _ & _ & WA & _). destruct (WA a ar Ha) as (r & Hr & _).
  rewrite conc_aadd by (rewrite Hr; eauto).
  replace (conc st a + (AREA_HDR + META_SIZE * k)) with (conc st a + AREA_HDR + META_SIZE * k) by lia. apply SL. exact Hk.
Qed.

Lemma rmrep_group_read : forall st m b gh,
  rmrep st m -> (s_groups st) !! b = Some gh ->
  ov_read_bytes psegs m (wa (conc st b)) 8 = Some (le8 (pw st (g_meta gh)))
  /\ exists w8 : byte, ov_read_bytes psegs m (wa (conc st b + 8)) 1 = Some [w8] /\ Z.land (bv_unsigned w8) 31 = g_active_idx gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b gh MR Hb. pose proof MR as (_ & _ & _ & _ & GR & _).
  destruct (GR b gh Hb) as (w8 & RW & Hw8). split.
  - rewrite <- (Z.add_0_r (conc st b)). apply (rw_cells_read_at psegs m _ _ 0 (C8 (pw st (g_meta gh))) 8 _ RW); reflexivity.
  - exists w8. split; [|exact Hw8].
    apply (rw_cells_read_at psegs m _ _ 8 (C1 w8) 1 _ RW); reflexivity.
Qed.

Lemma rmrep_area_check_read : forall st m a ar,
  rmrep st m -> (s_areas st) !! a = Some ar ->
  ov_read_bytes psegs m (wa (conc st a)) 8 = Some (le8 (wz (a_check ar + bv_unsigned rr_secret))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a ar MR Ha. pose proof MR as (_ & _ & _ & AR & _ & _).
  destruct (AR a ar Ha) as (HD & _ & _).
  rewrite <- (Z.add_0_r (conc st a)). apply (rw_cells_read_at psegs m _ _ 0 (C8 (wz (a_check ar + bv_unsigned rr_secret))) 8 _ HD); reflexivity.
Qed.

Lemma rmrep_ctx_secret_read : forall st m,
  rmrep st m -> ov_read_bytes psegs m (wa RCTX) 8 = Some (le8 (wz (rsec (c_init_done (ctx st)) (c_secret (ctx st))))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m (_ & (HD & _) & _).
  rewrite <- (Z.add_0_r RCTX). apply (rw_cells_read_at psegs m _ _ 0 (C8 (wz (rsec (c_init_done (ctx st)) (c_secret (ctx st))))) 8 _ HD); reflexivity.
Qed.

Lemma rsec_init : forall d v, d <> 0 -> rsec d v = v + bv_unsigned rr_secret.
Proof. intros d v H. unfold rsec. destruct (Z.eqb_spec d 0); [lia|reflexivity]. Qed.

Lemma wz_mod64 : forall x, wz (x mod 2^64) = wz x.
Proof. intros x. apply bv_eq. unfold wz. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_mod. lia. Qed.

Lemma rsec_range : forall x, 0 <= x mod 2^64 < 2^64.
Proof. intros x. apply Z.mod_pos_bound. lia. Qed.

Lemma rreserved_disjoint : forall b n, ranges_free ref_reserved b n = true ->
  (b + n <= 0x10000 \/ 0x16000 <= b) /\ ((b + n <= 0x16000 \/ 0x2d000 <= b)
  /\ (b + n <= 0x2d000 \/ 0x2e000 <= b) /\ (b + n <= 0x2e000 \/ 0x60000 <= b)).
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$EOp%1p%2p%3p%4p'2g0000p,4CE__O1g001N!s4/2fS10Q10g003DS11g003^S12g004>g005Sf1f0O3g007=S13!s0%]S14Q11Q!sN$86S15g008TS16g0091S17g009NS18f2f1O2S19g009kS1:g00:IS1;Q!s%Og00:nS1<O1!s$9S1=!s3/>O2Q17Q18Q1>Q1:!t3M;SS1?Q!t6'S1@!t=;AO1S1BO2S1Cf2O2O2S1DQ15Q16!tG$9!tDMQ1?!s%$;!tE-EO1S1F!tJ9!sH%G!uX,G!t:L?Q1E!s{?HO1S1IO2S1J!uK%!uHX?Q!u1?O1S1K!u3,K!s}$=O1S1LO2S1M!tG=H!sc%N!sc,N!w+R@!te?O1S1OO2S1P!tQ'3O!xH&Q!s4%3g00<8S1R!{`%Q1D!s<$!s4'Q!s4$O2S1SO2g00<SS1T!sC'!uE+8f3f!s{$UQ!ze+Cf!t9$S1V!sO-UQ!xS+J!sF'W!sF1!vf'M!sF%!sC1!vF'P!sC'!sj&XO2S1Y!uH&Q!uC,V!s7$S1Z!s7'Y!s7&[O2f0O3i205lemmapB0120g00=DS1\!u|$Q!sI$2Q1SQ14Q1[!s}-W!vB0X!vB+]!vB$=eS1^p-0!s%%i211BpB1121Q14g00>`S1_!sB%!s7%?GS1`O4S1aQ1Rg00?eS1b!sf+!sa%pB1000Q!s_'!s>%!s8$4Q!st-Q14O4S1cO4S1d!st%@TS1e!s_2!tZ%Q1aO4S1fg00AFS1gg00AfS1h!sP74g00BY!t3%O2S1iQ1cQ1aQ!sT'!sK%Q1i!s+$`Q1TO8O8S1jO7S1k!vH'!yD'4f!vM$l!yD/4!x?'3S1mg00CFS1n!vB+D9!s1,oO3S1oQ1mO4!zH4l!yw/!sy$S1p!sF1!yw,!sF&q!sF1!yz,!ta+2S1rO2S1s!yx5p!u%&t!s7's!s7&u!yU$;!yo%Q1\!yL$X!yj'RQ1ZQ1]O2!vN$u!sw-q!yr0r!yr+vO2Q!ym-!x4/!sd$!w'45f!wp$w!w'/5!w'-xQ!v~'Q1oQ1xO4!tT-!sk%w!vl/!sb/y!w?4w!vw/!sQ$S1z!sF1!vw,!sF&{!vz&|!s~+}!v:&y!tY-z!sB&~!s7'|!s7%20O2S21!v5<c!sj$e!ss$!u_/yO4Q1}Q21f0O;!wg0qQ1r!wg-m!s+$tQ1v!up%4Q20!tf-{!wo03!tc&2O2S23!wrS6f5O2S24!wr$S25!wu&6O2S26!v<'27!u?027!wx524!wx/6!wx,28!sQ7!wx,!sQ/9!xK324!x'/!sQ$S2:!x'$!sY&;O2S2<!vV%!t9%29!t?,!sR%3Q!v;%=O2S2!u]$?!x$B28!ug18O4Q2<Q2>!s^C9!s^19O4Q2;Q2=!x`%!xb0!zB%!xb+x!z=-~Q2!#;t%!xj$7g00E_S2@!uL'5!xo/26Q!}`&2AO2Q!#7g3i221A!s1$2S2BQ1d!z\'fQ1gQ1j!y$37!xk%C!y$&D!y$&7O2S2E!w>&Q!tZ,!#=L/2E!tZ+Ff0!xg4C!y:$S2G!y=&!sz$H!x:+I!sW7!y@,7!y@+!sN7!y=,!sN-2!#?Y$2JO2S2KQ2K!we1KO4O=!#<o'F9S2LQ25Q26!w^,2AQ2?!wN&I!um-G!um0H!um+MO!}7C!sj+!w5%8!u|%N!#6'%!~7-!w=$8!s;&O2S2O!u41O!}<6N!w$&P!w$&8O2S2!#BO&S2R!sW7KO2S2S!w'&!sW$T!sW+U!sW7!w1,8!w11S2VO2S2W!vY&!vK+P!vK0!#C`'2XQ!sR%eQ2RQ2Xf0Q2WQ2W!u]1WO4O6!|H+2LQ2GQ2H!wh-F!s+$MQ2J!|@+U!tK-S!tK0T!tK+Y!wpS9!v;%Z!wp:9!wp-[!u91[!wp%!sv/2Z!#6-%!sm1J!sm0\!wD4Z!wu&]!wu&9O2S2^!wu+_!sW7NO2S2`!wx&!sW$a!sW+b!w~&cO2S2d!vo&\!x+1]!v_0^!tl+eQ!s]%fO!#;OB2\!v-1\O4Q2dQ2f!sC$_Q2ef0Q2cQ2c!sN1c!xi%!xk0SQ2T!xk-O!s+$X!s+$YQ2V!#65,b!u:-`!u:0a!u:+g!xsS:!v`%h!xs,S2i!xv0:!s>+jO2S2k!uI1k!xy6h!xy::!xy-l!s\7K!s\5M!s\0m!x~4h!x~&n!x~&:O2S2o!u%+p!x~&qO2S2r!w&&!tJ%m!y+1n!vp0o!tA+s!sh&tO2S2uO2S2v!y4Cl!vA1lO4Q2rQ2u!s^Cm!s^1mO4Q2qQ2t!sC$pQ2sf0Q22Q22!sN12O4S2w!yo%!yq0`Q2a!yq-[!{s-e!s+$g!#9G%!yy+ig00FYS2xQ!y$&S2yO2Q1bQ!#<X7!yb2;!wD%z!yb/{!yb0;!s>+|O2Q2@Q2xQ!sV&S2}Q2|O2g00G5S2~Q2{Q2}f0Q2|Q2|!uh1|O4O6!yW4z!z5:!tC'O2!sY7!z28!sYAN!sY5P!sY/!vs'S30Q30!u1030!#=9/GfS31!w2'!wo+@Q2yQ2jO2Q2v!w_&|Q2x!v_&S32!wYA2xQ18f<!sR%3!v{%34!wN0<!wN'35!wN%34!t/&<O2S36O2S37!zm<2@Q2~Q34!uP14O4Q35Q36f0O;!vU333!wc,S38!wf0!t[,9!w6533!wi:<!wi<33!wi:<!wi3S3:O2S3;Q3;!uB1;!wl,Q31!w?&!wf/}Q!wL$3!s9$4Q38Q2x!u['S3!t7$!#7+B!wm%=!w8%=!|B%!wJ%=!tj%>!tb1>!#6h43=!vt/?!vt0=!s>+@O2S3A!sb7!vw8=!vw==!vw:=!vw5B!vJ,x!tv'S3CQ!t\%DQ!sG%eQ3AQ3D!ye$?Q3Cf0Q3@Q3@!up1@!~M$3BQ3B!s?1B!#B%/31!wH'!wp'37!tR&3<Q!ys$3:!#5A&3!wG%!vF$S3E!wwM>!sX%F!ww/>!uj%G!tl1G!ww+2xQ3F!uy&H!wl0!#6#'3IO2S3J!w94F!wl,S3K!wo0!sb,L!wr6F!wr:>!wr1S3MO2S3N!sh+3H!v7&>O2S3OO2S3PQ!sF%eQ3JQ3P!~vCH!u}1HO4Q3IQ3O!~v$3NQ3N!sG1N!x43!w\%!x3+>!th'CQ!wo$3B!x3+K!vy'KO2S3Q!x4M?!uU%R!x4/?!x4%S!tl1S!x40R!}#%!v@%!sW&T!wB4R!w{/U!w{0?!s>+VO2S3W!sb7!w~8?!w~3XO2S3Y!vB&T!tr1!v,$ZQ!t2%[Q!sR%\O!#FVB3T!ur1TO4Q3YQ3\!sC$WQ3[!xO$UQ3Zf0Q3VQ3V!sW1V!}`%XQ3X!s?1X!#Fx131!w}'!xU+G!s+$P!x['QQ!{=$3M!#@,+3V!w?$!vc$S3]!x\M@!sX%^!x\/@!x'%_!tv1_!x\0^!x\/!sW&`!sF1!w0$a!xQ0@!xQ+bO2S3c!xQ4^!xQ,S3d!xT0!sb,e!xW+fO2S3g!vD&!tM'3a!v&&@O2S3hO2S3iQ!sQ%j!xVE`!ul1`O4Q3gQ3j!sC$cQ3i!~BCa!sg1aO4Q3bQ3h!~B%fQ3f!sG1f!xn5!x6%!xm+S!{-03ZQ!xO$3X!xm-d!w;'NO2S3k!xnMA!vD%l!xn/A!x=%!#HB03m!xn0l!xn/!sW&n!sF1K!sF&M!sF'o!x]4l!x]/p!x]0A!s>+qO2S3r!x`&sO2S3t!v7&!t?$!s}+!tE&!ux$uQ!s]%v!s]&wO2S3x!xlEn!uj1nO4Q3tQ3x!s^Co!s^1oO4Q3sQ3w!sC$rQ3v!y1$pQ3uf0Q3qQ3q!sW1q!~|$!#L0$!#Kw331!xI'!y%+_!{X,3i!y/'kQ!|%+!y1-q!wK$!vo$S3y!y0MB!sX%z!y0/B!x7%{!u31{!y00z!y0/!sW&|!sF1!y0,!sF&}!sF1!x1$~!x}0B!x}'40O2S41!xF%4!s'$!#Bn%!t4%!sr+3~!uo&BO2S44O2S45!s\&6O2S47!x|E!#Mr03|O4Q43Q47!s^C}!s^1}O4Q42Q46Q1eQ41Q45!#3JB~!sg1~O4Q40Q44f0O;!y<>!xT%!y;+mQ!|353uQ!xs$!y;,!t6$!$-G%HFg00HfS48O1g00IRQ!s0&J2!sG%JPQ10f2O2f!s<$nQ10O1O4g00KL!s2$g00Kjg00LNS49!s8'M9S4:g00MXS4;Q4;g00N8S4<g00NXS4=Q!sQ&Q4:Q!sG$Q!sB$O<S4>!sB;`S4?!sB:PDS4@!t~%PoS4A!s1%QRS4B!u`$<O2S4CQ!s4&!$+m%2O3S4Dg00R5S4Eg00R\S4F!sH$>O2S4GO4Q1gO7S4HQ!tH9Q!tC$Q!t>$Q4GQ!sd&BO2O3Q4EQ4C!si&O7Q!uj9Q!ue9!t>BD!t'$!t;%GO2S4I!ty+J!tyHI!sd'I!ty~!ty4KO2S4K!ty+L!tyHK!sd'L!ty~!ty4NO2S4M!ty+N!tyHM!sd'O!ty6g00S!sj8f4O6O7!s$%g00ScQ4;O1!uPS!zaCI!vXb!ynCK!t-b!x{CM!t-4!so:!wqC!wh%!$4z1A!$4H,4OO2!t;2!s$&8g00TE!t',<O2g00Tgf0f2g00UYQ12Q!#z]$1!$=E$V3f0f!#pT&dg00V_!#4I$W>f1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__p!sB%8!#82'!#<V+18f0f1O2S4P!#=x-0!#>v$!sL'4P!#=d-!sC6!#=a+!sC6N!sC&P!sC%f!#@#,!tU-1f2O2S4Q!tU,Gf1!ss2Q!tU,K!sC7!tU'N!sC&!s@,!tR&4O!s@%!#;:%B100!#<h$6!s+$7!s+$8f0Q22fBfCf1O4i297__arith!w6$9i2:1H!s1$:!s+~B012:i2;1n!s1$;i2<1b!s1$<i2=<CEIL_RANGE__!sX$=o").
Qed.

Lemma rreserved_disjoint1 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  b + n <= 0x10000 \/ 0x60000 <= b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma rwr_in_image : forall st rid a len,
  rregions_wf st -> wr_in st rid a len ->
  ((a + len <= 0x2d000 \/ 0x2e000 <= a) /\ (a + len <= 0x2e000 \/ 0x60000 <= a)) /\ 0 <= a /\ a + len <= 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len (_ & WR & _) (r & Hr & H1 & H2 & H3).
  destruct (WR rid r Hr) as (B0 & _ & L0 & BC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  destruct (rreserved_disjoint _ _ RF) as [_ D2]. pose proof (round_up_pg_ge (r_len r)). pose proof (lr_lo_ge r). lia.
Qed.

Lemma rwr_in_other : forall st rid a len rid' r',
  rregions_wf st -> wr_in st rid a len -> (s_regions st) !! rid' = Some r' -> rid' <> rid ->
  a + len <= lr_lo r' \/ r_base r' + round_up_pg (r_len r') <= a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len rid' r' (_ & _ & DJ & _) (r & Hr & H1 & H2 & H3) Hr' Hne.
  destruct (DJ rid r rid' r' Hr Hr' ltac:(congruence)); lia.
Qed.

Lemma rarea_lr_lo : forall st a ar r, rregions_wf st -> (s_areas st) !! a = Some ar -> (s_regions st) !! (fst a) = Some r ->
  lr_lo r <= r_base r + snd a.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st a ar r (_ & _ & _ & WA & _) Ha Hr. destruct (WA a ar Ha) as (r0 & Hr0 & _ & _ & _ & _ & LO).
  rewrite Hr in Hr0. inversion Hr0; subst. exact LO.
Qed.

Lemma rmrep_ctx_ext : forall st st' m,
  ctx st' = ctx st -> (forall p, conc st' p = conc st p) -> rmrep_ctx st m -> rmrep_ctx st' m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m Hc Hconc H.
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  assert (E1 : rctx_head_cells st' = rctx_head_cells st) by (unfold rctx_head_cells; rewrite Hc, !Hpw; reflexivity).
  assert (E2 : actives st' = actives st). { unfold actives. apply map_ext. intros. unfold active. rewrite Hc. apply Hpw. }
  assert (E3 : usages st' = usages st). { unfold usages. apply map_ext. intros. unfold usage. rewrite Hc. reflexivity. }
  assert (E4 : unmap_seqs st' = unmap_seqs st). { unfold unmap_seqs. apply map_ext. intros. unfold unmap_seq. rewrite Hc. reflexivity. }
  assert (E5 : bouncess st' = bouncess st). { unfold bouncess. apply map_ext. intros. unfold bounces. rewrite Hc. reflexivity. }
  assert (E6 : ctx_tail_cells st' = ctx_tail_cells st). { unfold ctx_tail_cells, brk_word. rewrite Hc. destruct (c_brk (ctx st)); rewrite ?Hconc; reflexivity. }
  unfold rmrep_ctx in *. rewrite E1, E2, E3, E4, E5, E6. exact H.
Qed.

Lemma rarea_rep_ext : forall st st' m a ar,
  (forall p, conc st' p = conc st p) ->
  (forall k, 0 <= k < NSLOTS -> get_meta_rec st' (aadd a (AREA_HDR + META_SIZE * k)) = get_meta_rec st (aadd a (AREA_HDR + META_SIZE * k))) ->
  rarea_rep st m a ar -> rarea_rep st' m a ar.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m a ar Hconc Hm (H1 & H2 & H3).
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  assert (Hmc : forall mr, meta_cells st' mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
  unfold rarea_rep. rewrite !Hconc, Hpw. split; [exact H1|]. split; [|exact H3].
  intros k Hk. rewrite Hmc, Hm by exact Hk. apply H2. exact Hk.
Qed.

Lemma rgroup_rep_ext : forall st st' m b gh,
  (forall p, conc st' p = conc st p) -> rgroup_rep st m b gh -> rgroup_rep st' m b gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st st' m b gh Hconc (w8 & H1 & H2).
  assert (Hpw : forall p, pw st' p = pw st p). { intros [p|]; unfold pw, oconc; [rewrite Hconc|]; reflexivity. }
  exists w8. rewrite Hconc, Hpw. auto.
Qed.

Lemma rshadow_rep_ext : forall st st' m rid r,
  get_shadow st' rid = get_shadow st rid -> rshadow_rep st m rid r -> rshadow_rep st' m rid r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros st st' m rid r Hs [H1 H2]. split; [exact H1|]. intros o v Ho Hc. rewrite Hs in Hc. eauto. Qed.

Lemma rmrep_ctx_frame : forall st m a bs rid,
  rregions_wf st -> wr_in st rid a (Z.of_nat (length bs)) -> rmrep_ctx st m ->
  rmrep_ctx st (write_to_mem m (wa a) bs).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs rid WF WI (H1 & H2 & H3 & H4 & H5 & H6).
  destruct (rwr_in_image st rid a _ WF WI) as (D & A0 & A1).
  assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
  assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
  assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
  assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
  unfold rmrep_ctx. unfold RCTX in *. split; [|split; [|split; [|split; [|split]]]].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - apply u64arr_frame; [exact H2|lia|lia|rewrite L1; cbn; lia].
  - apply u64arr_frame; [exact H3|lia|lia|rewrite L2; cbn; lia].
  - apply u8arr_frame; [exact H4|lia|lia|rewrite L3; cbn; lia].
  - apply u8arr_frame; [exact H5|lia|lia|rewrite L4; cbn; lia].
  - apply rw_cells_frame; [exact H6|lia|lia|cbn; lia].
Qed.

Lemma rmrep_globals_frame : forall st m a bs rid,
  rregions_wf st -> wr_in st rid a (Z.of_nat (length bs)) -> rmrep_globals m ->
  rmrep_globals (write_to_mem m (wa a) bs).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs rid WF WI (H1 & H2 & H3 & H4 & H5).
  destruct (rwr_in_image st rid a _ WF WI) as (D & A0 & A1).
  unfold rmrep_globals. unfold RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. split; [|split; [|split; [|split]]].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H2|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H3|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H4|lia|lia|cbn; lia].
  - apply rw_cells_frame; [exact H5|lia|lia|cbn; lia].
Qed.

Lemma rarea_rep_frame : forall st m a bs ar0 ar,
  rregions_wf st -> (s_areas st) !! ar0 = Some ar ->
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (conc st ar0 + 4096 <= a \/ a + Z.of_nat (length bs) <= conc st ar0) ->
  rarea_rep st m ar0 ar -> rarea_rep st (write_to_mem m (wa a) bs) ar0 ar.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs ar0 ar WF Har A0 A1 D (H1 & H2 & H3).
  unfold rarea_rep. split; [|split].
  - apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
  - intros k Hk. apply rw_cells_frame; [apply H2; exact Hk|lia|lia|]. unfold AREA_HDR, META_SIZE, NSLOTS in *. cbn. lia.
  - apply rw_cells_frame; [exact H3|lia|lia|cbn; lia].
Qed.

Lemma rgroup_rep_frame : forall st m a bs b gh,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (conc st b + 9 <= a \/ a + Z.of_nat (length bs) <= conc st b) ->
  rgroup_rep st m b gh -> rgroup_rep st (write_to_mem m (wa a) bs) b gh.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs b gh A0 A1 D (w8 & H1 & H2). exists w8. split; [|exact H2].
  apply rw_cells_frame; [exact H1|lia|lia|cbn; lia].
Qed.

Lemma rshadow_rep_frame : forall st m a bs rid r,
  0 <= a -> a + Z.of_nat (length bs) <= 2^64 ->
  (r_base r + round_up_pg (r_len r) <= a \/ a + Z.of_nat (length bs) <= r_base r) ->
  rshadow_rep st m rid r -> rshadow_rep st (write_to_mem m (wa a) bs) rid r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m a bs rid r A0 A1 D [HW HB]. split; [apply wr_at_write; exact HW|].
  intros o v Ho Hc. destruct (HB o v Ho Hc) as [Hb Hv]. split; [|exact Hv].
  apply bytes_at_write_other; [exact Hb|lia|lia|cbn; lia].
Qed.

Lemma rarea_conc : forall st a ar, rregions_wf st -> (s_areas st) !! a = Some ar ->
  exists r, (s_regions st) !! (fst a) = Some r /\ conc st a = r_base r + snd a
            /\ 0 <= snd a /\ snd a + 4096 <= round_up_pg (r_len r) /\ snd a mod 4096 = 0 /\ r_kind r <> RKGroup
            /\ 0 < r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st a ar (_ & WR & _ & WA & _) Ha. destruct (WA a ar Ha) as (r & Hr & A0 & A1 & AL & NK & _).
  destruct (WR _ r Hr) as (B0 & BAL & _ & BC & _).
  exists r. rewrite (conc_region' st a r Hr). repeat split; auto.
Qed.

Lemma rgroup_conc : forall st b gh, rregions_wf st -> (s_groups st) !! b = Some gh ->
  exists r, (s_regions st) !! (fst b) = Some r /\ conc st b = r_base r + snd b
            /\ r_kind r = RKGroup /\ 0 <= snd b /\ snd b + 16 <= round_up_pg (r_len r) /\ snd b mod 16 = 0
            /\ 0 < r_base r /\ r_base r + round_up_pg (r_len r) <= alloc_ceiling.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st b gh (_ & WR & _ & _ & WG) Hb. destruct (WG b gh Hb) as (r & Hr & K & B0 & B1 & AL).
  destruct (WR _ r Hr) as (R0 & _ & _ & RC & _).
  exists r. rewrite (conc_region' st b r Hr). repeat split; auto.
Qed.

Lemma rmrep_wr8 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p < round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> ~ (snd b <= snd p < snd b + 9)) ->
  0 <= v < 256 ->
  rmrep (wr8 p v st) (write_to_mem m (wa (r_base r + snd p)) [b8 v]).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p v r MR TK Hr Hk Ho Hgrp Hv.
  pose proof MR as (WF & CX & GL & AR & GR & SH). pose proof (lr_lo_group r Hk) as LRr.
  assert (WI : wr_in st (fst p) (r_base r + snd p) (Z.of_nat (length [b8 v]))).
  { exists r. cbn. repeat split; auto; lia. }
  destruct (rwr_in_image st _ _ _ WF WI) as (D & A0 & A1). cbn [length Z.of_nat Pos.of_succ_nat Pos.to_nat] in D, A1.
  assert (Hconc : forall q, conc (wr8 p v st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [|split; [|split]]]].
  -   exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|]. eapply rmrep_ctx_frame; eauto.
  - eapply rmrep_globals_frame; eauto.
  - intros a ar Ha. cbn in Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & _).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra) as LRa.
    apply rarea_rep_frame; [exact WF|exact Ha|lia|cbn; lia| |exact (AR a ar Ha)]. rewrite Ca. cbn.
    destruct (N.eq_dec (fst a) (fst p)) as [E|NE].
    + rewrite E in Hra. rewrite Hr in Hra. inversion Hra; subst ra. congruence.
    + destruct (rwr_in_other st _ _ _ _ ra WF WI Hra NE); cbn in *; lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _). pose proof (lr_lo_group rb Kb) as LRb.
    apply rgroup_rep_frame; [lia|cbn; lia| |exact (GR b gh Hb)]. rewrite Cb. cbn.
    destruct (N.eq_dec (fst b) (fst p)) as [E|NE].
    + rewrite E in Hrb. rewrite Hr in Hrb. inversion Hrb; subst rb. specialize (Hgrp b gh Hb E). lia.
    + destruct (rwr_in_other st _ _ _ _ rb WF WI Hrb NE); cbn in *; lia.
  - intros rid r' Hr' Hk'. cbn in Hr'.
    destruct (N.eq_dec rid (fst p)) as [E|NE].
    + subst rid. rewrite Hr in Hr'. inversion Hr'; subst r'.
      destruct (SH (fst p) r Hr Hk) as [HW HB]. split; [apply wr_at_write; exact HW|].
      intros o v' Ho' Hc.
      destruct (Z.eq_dec o (snd p)) as [->|NEo].
      * rewrite cell_read_wr8_same in Hc by assumption. inversion Hc; subst v'. split; [|lia].
        apply bytes_at_write_same; cbn; lia.
      * rewrite cell_read_wr8_other in Hc by exact NEo. destruct (HB o v' Ho' Hc) as [Hb Hv']. split; [|exact Hv'].
        apply bytes_at_write_other; [exact Hb|lia|cbn; lia|cbn; lia].
    + eapply rshadow_rep_ext; [apply get_shadow_wr8_other; exact NE|].
      pose proof (lr_lo_group r' Hk') as LR'.
      apply rshadow_rep_frame; [lia|cbn; lia| |exact (SH rid r' Hr' Hk')].
      destruct (rwr_in_other st _ _ _ _ r' WF WI Hr' NE); cbn in *; lia.
Qed.

Lemma rmrep_wr16 : forall st m p v r,
  rmrep st m -> ticks_ok st ->
  (s_regions st) !! (fst p) = Some r -> r_kind r = RKGroup -> 0 <= snd p -> snd p + 2 <= round_up_pg (r_len r) ->
  (forall b gh, (s_groups st) !! b = Some gh -> fst b = fst p -> snd p + 2 <= snd b \/ snd b + 9 <= snd p) ->
  0 <= v < 65536 ->
  rmrep (wr16 p v st) (write_to_mem m (wa (r_base r + snd p)) (le2 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p v r MR TK Hr Hk Ho Ho2 Hg Hv.
  rewrite le2_split by lia.
  change (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256); b8 (v / 256)])
    with (write_to_mem (write_to_mem m (wa (r_base r + snd p)) [b8 (v mod 256)]) (wa (r_base r + snd p) + 1) [b8 (v / 256)]).
  rewrite wa_succ. unfold wr16. rewrite (wr8_mod st p v).
  replace (r_base r + snd p + 1) with (r_base r + snd (aadd p 1)) by (unfold aadd; cbn; lia).
  replace (Z.shiftr v 8) with (v / 256) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (Z.mod_pos_bound v 256 ltac:(lia)).
  assert (Hd : 0 <= v / 256 < 256) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  apply (rmrep_wr8 (wr8 p (v mod 256) st) _ (aadd p 1) (v / 256) r).
  - apply rmrep_wr8; auto; [lia|]. intros b gh Hb E. specialize (Hg b gh Hb E). lia.
  - apply ticks_ok_wr8. exact TK.
  - cbn. exact Hr.
  - exact Hk.
  - cbn. lia.
  - intros b gh Hb E. cbn in Hb, E |- *. specialize (Hg b gh Hb E). lia.
  - exact Hd.
Qed.

Lemma rmrep_meta_store4 : forall st m g (f : meta -> meta) (off : nat) v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  (forall mr, cell_at (meta_cells st mr) off = Some (C4 (wz (match off with 24%nat => m_avail mr | _ => m_freed mr end)))) ->
  (forall mr, cell_upd (meta_cells st mr) off (C4 (wz v)) = meta_cells st (f mr)) ->
  (off = 24%nat \/ off = 28%nat) ->
  rmrep (upd_meta g f st) (write_to_mem m (wa (conc st g + Z.of_nat off)) (le4 (wz v))).
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#3vnp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep'2p'3p'4g0000p,4CE__O1g001N!s4/W\g00XnS10g00YQS11g00:IS12Q!s%1g00:nS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00YoS1;Q10Q11Q15!s\%<O1pB1000g00ZQS1=g00[_S1>Q1>!s?+\oS1?g002fS1@g00]NS1Af5f4O2g00_1f6!s1&`IS1BQ1=!s%$Bg00`cS1CQ1CQ1BQ1@Q!sd$<8S1Dg003DS1EQ1;Q1C!un$b3S1F!s`$Cg00bGS1GQ!t^$b[g00c9S1Hg00cWS1I!so%d0S1JO4S1Kg00dIQ1HQ1Ig00djS1L!t=$Jg00eHO6S1MQ1CO4S1Ng00efS1O!t7$KQ!s?+Pf2g00f?S1Qf:O1O6g00gPS1RQ1Cf1O2S1SO3Q1DQ!u2$FYS1Tg00W>S1Uf0O2S1Vg00h2S1Wf0g00hNS1XO2O2S1YQ1EQ1=f8g00i^S1Z!t8$9NS1[g00jlS1\g00l>S1]g00l[S1^f0!sa%_O2S1`O3O2O2i201kpB0120O2i212ar!s4$1O2i221a!s3$2!tp$TQ1Uf3O2S1aQ1Wf3g00mnS1bg009kS1c!yU$!yM&dQ1cQ!yD%eO2S1fO2O2Q1>!u'$;g00nKS1g!wg$oYS1hg010hS1if:f0O2f6O2Q1RQ1gg012AS1jg013OS1kQ1?Q1@f6g014`S1lf0O1!s:&0Q1lf1!s512!s513!s514!s515!s516!s517!s518!s519!s51:!s51;!s51<!s51=!s51>!s51?!s51@!s51A!s51B!s51C!s51D!s51E!s51F!s51G!s5,g0161S1mfHO1Q1lfIO1i233n22i243n23n0112300020010124i253n21!s>$5!s>,3i263n20!s>$6!s>,5i273n19!s>$7!s>,6i283n18!s>$8!s>,7i293n17!s>$9!s>,8i2:3n16!s>$:!s>,9i2;3n15!s>$;!s>,:i2<3n14!s>$<!s>,;i2=3n1!uN%=!s>&112<i2>3n12!s>$>!s>,=i2?3n1!uf%?!s>,>i2@3n1!uf%@!s>,?i2A2n!ue%A!s=,@i2B2n!ud%B!s=,Ai2C2n!uc%C!s=,Bi2D2n!ub%D!s=,Ci2E2n!ua%E!s=,Di2F2n!u`%F!s=,Ei2G2n!u_%G!s=,Fi2H2n!u^%H!s=,Gi2I2n!u]%I!s=,Hi2J2n!u\%J!s=,Ii2K1n!s<$K!s<,JS1ni2L3off!sA$L!sA,KO1O1O2O3i2M2mrpB112M!#3;$g00IRS1oQ!#3;$17BS1pQ1if;f0O2f7Q1jQ1kf6!sh$3!s?%8f0!su%!so%g00E_S1qQ1EQ1?f7g018RS1rQ!s%gg0191S1s!#5T$tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20!u4$!s$4S2!uI$!u+%!tF02!sJ-2O3O2Q1Ag019PS23f:f9f<O3g01:bS24f;g01;fS25Q1[g01<nS26f<f:O2g01><S27f8!vN$1g01>\S28Q1kf7!vp%O2!#=M$!s+5f0!#=,$Q!#=$0Q1DQ!#<v+Q!#<q&Q1NQ1Pf2Q1Qf<O1O6Q!#;G'!#:o&:Q!#::&!#:5&!#:/&!t4S3Q1Qf=!t49;Q1Zf3Q1_O2!t;7!#;7+7O2S29Q1Wf7Q!#:e1!zK$Q1hQ1if>!zF$:!#:V&!zN%!#6?%:Q!#:G&n!{Y<!{S/Q!{N&Q!{I%?!t%$;!{I&:O!{I+?f<!{I1Q!{D+;Q!yK-;Q!y4+Q23f>f=f@O3Q24f?Q!x}$Q26f@f>O2Q27!w]$2O1Q!xn%;!xnG!wWK5Q1Qf?!wW9=Q1Zf5!wW6!t&J6Q1Qf@!t&%RQ1Cf2O2!t12>Q1Zf6!t14!xZ,;O2Q1Wf;!xW?B!wT$>!xW8>!xWaC!t%$?!xW&>!xW,Cf@!xW;?!xW/?!xW1BfAfD!xW%C!xW,DfB!xW%@!xW0?!xWG!wJB8Q1QfB!wJ-4!wJ4@Q1Zf8!wJ-!sxA9Q1QfC!sx-5!sx+!w{'1O2S2:Q1Wf1Q!#GC$!t9&AQ1Zf9Q1[Q1\Q1]Q1^!sR%;O2S2<!tN%!sm,?!xj%?!xj?F!wg$B!xj8B!xjaG!t%$C!xj&B!xj,GfD!xj;C!xj/C!xj1FfEfH!xj%G!xj,HfF!xj%D!xj0C!xjG!wj<;Q1QfE!wj-7!wj44!v{%4!wg1DQ1Zf<!wg04O2!s$$!wa'!sg'5!sg%5!sg1EQ1Zf=!sg05O2S2=O2S2>!tT+!sh$C!sh%C!xN?J!wK$F!xN8F!xNaK!t%$G!xN&F!xN,KfH!xN;G!xN/G!xN1JfIfL!xN%K!xN,LfJ!xN%H!xN0G!xNGDQ!#;,'!w&/HQ1Zf@!w&08!wk'!v|,!vR$WfF!v|?M!uy$I!v|8I!v|aN!t%$J!v|&I!v|,N!w?$!v|8J!v|/J!v|&fIQ1AfOfN!z>$g01?eS2?fPO1!s5%ANS2@fPfO!sF'C5S2AfO!sF'D`S2B!sF/FIS2C!s7%g01H3S2D!s4%!s$'!x>&OfNfQ!x>%P!x>,Q!so$27fM!x>0L!x>'f0Q2?fR!tL$Q2@fSfR!|G%2A!s<+B!s<-C!s2&2D!s/%!tS,!se$TfS!se+S!se+!s<,C!s2&2D!s/%!u80SfRfU!u8%T!u8,U!sW%7fQ!u80P!u8/@fVfU!tG+V!tG+WfV!tG+!s2%2D!s/%!u+-AfW!sW+XfW!sW+!s2%2D!s/%!tv-WfVfY!tv%X!tv,Y!sU%7fU!tv0T!tv/AfY!t9+[fZ!t9+!s2%2D!s/%!th+Bf\f[!sK+!s2%2D!s/%!t\+[fZf]!t\%\!t\,]!sS%7fY!t\0X!t\/Bf^f]!t,+_f^!t,%!s/$!s=+`f_!s=%!s/%!tB%_f^fa!tB%`!tB,a!sQ%7f]!tB0\!tB/Cfbfa!sw%cfb!{9$I]S2EfdfZfVfAfNO5Q1Bg01KES2FQ2FQ!#=u'2F!#91%H!s=$G!#_?$Q1LQ2FO4S2GQ1O!s:3Hg01LWS2!#_l$@f[O3S2Jg01M4S2Kfe!#9k&2Ff0O2S2L!#4B%EQ1@Q26fe!wG%[g01NGS2Mf0O1g01OWS2N!sy/O!#4|/Q2!}u%!s4$[Q2OQ!#]s%!s%28!v9$!s$+S2PO2S2Qg01P4S2Rg01QIS2Sf0!sD%T!s{&EQ1@g01RXS2UQ2OQ!s]%VQ1U!tR$g01S8S2WQ1Eg01SQS2Xg01TbS2Y!u5&V2S2ZO3S2[!zM%1W!u'$!uT$O2S2\!uz-!s>'!t4$!t1&!uL%!s=&TO2S2]g01WCS2^!#gX'O2S2_!{3%S2`!}$'O2i2N1!#aX$NO2Q1BQ!xT@2GQ2HQ!x,+\O3S2aQ2Kff!x$$!wv4ff\!wv$!tl+N!s`/b!wl2b!wl0b!uY%!w,0!uv$!s?%S2c!uu%!uD/!u?%!{}&dfcff!{}%e!{},ffd!{}%b!{}0a!{}/!uvK^O3S2dQ2Kfh!uv9h!}|$!uv6!s`$e!uv2e!uv0e!uv;!s?%S2f!uv5!u-J_O3S2gQ2Kfi!}$-!y:$h!u82i!#3n$!u8$1!u8/!sj$i!u82i!u80i!u8&RQ2Sf!|a&j!uD3!sK%S2k!|>'Q!|9$Q2XQ2Y!tA%!|&$l!|&21!{:%m!st1!ts&!|&5!s=$jO2Q!{z2n!{z'o!vb,!yT$hfgfj!yT%i!yT,jfh!yT%f!yT0e!yT-!wFFaO3Q2Kfk!wC-3O2S2p!wC2lfb!wC+4!wC/bO3S2q!wC2q!wC0q!wC/4!wC%r!wC3q!vI/!w@14!w@+s!w@24!vX%t!w@34!w@9!s=$rO2S2u!wC3v!wC'w!{#3!uu$mfc!uu+5!uu/cO3S2x!uu2x!uu0x!uu/!#tt$2y!uu3x!uu=5!uu+z!uu25!u2%{!uu35!uu/S2|!ux,!s@$yO2S2}!ux3~!ux&30!z;0lfkfn!z;%m!z;,nfl!z;%j!z;0i!z;2!vZ$ofe!vZ+7!vZ/eO3S31!vZ2!sC'fO3S32!vg/32!}V%33!vj&8!vj$34!vj2!sN+5!vm88!vm'36!vm28!v#$37!vm38!yd98O1Q!tK$!vg13!#L2%S39!y_-!uS1gO3S3:!uS0:!y</9!uP%;!uP3:!y<=9!uM+<!uM29!te%=!uM39!uM99O1Q!tH$!uM2>!uM'?!y4-pfofr!y4%q!y4,rfp!y4%n!y40m!y4/!v/1iO3S3@!|E0!sA'jO3S3A!v</<!v<%B!v<3A!v<=<!v<&!v92<!uQ%C!v93<!v99<O1Q!tE$!v92D!v9'E!x^/!u:-kO3S3F!u:/=!u:%G!u:3F!u:==!u:9=!tR%H!u:3=!u:9=O1Q!tE$!u:2I!u:'J!xK+tfsfv!xK%u!xK,vft!xK%r!xK0q!xK2!ut-mO3S3K!ut/?!ut%L!ut2!sX+nO3S3M!v%=@!v%9@!uA%N!v%3@!v%9!s=$!t^$@!t^%O!v55P!v5'Q!tz;oO3!tw=A!tw+S3R!tz0A!t-%S!tz3A!tz9A!tz+A!tz%T!tz5U!tz'V!x/&xfwfz!x/%y!x/,zfx!x/%v!x/0u!#7b4!u\-q!u\?D!wU9D!te%W!uY3D!uY9D!uY+D!tY$!uV4X!uV'Y!tO3E!w,-Z!tR0E!so$!tO2E!tO9E!tO+E!tO7!tJ%[!vz&|f{f~!vz%}!vz,~f|!vz%z!vz0y!vz-!u-/G!u-&S3\O1S3]!u10H!u17H!u19H!u1+H!u1%S3^!u47_!t00I!t07I!t09I!t0+I!t0'`!t03!v9%p+01Ap+01@p+01C!vB$p+01B!vE+!s>$!sM$!vK%~!vK0}!zG/!ty'K!ty7L!ty9L!ty+L!x69!sn3M!sn9M!sn+M!sn7!ud,Ep+01Dp+01G!ud+F!ud0G!sM$!ud$!v3%!ug-!v:$!}38MfO!th9P!th+P!wS'a!tk1g01XZS3bp+01J!wS$f{fQfffsfMO7Q1Tg01ZCS3cfQO1!s|&QO!#B{+!sY$O3S3dO2!st$[WS3eQ1=Q1Z!x$$Q!#f5-x!yt%fO2S3g!sK$!u:%!ur$Lf0O2!v%,L!uf%2S3h!sj0y!zb'iO3i2O1gpB012OQ3eQ1@!se,Kp!yN&!t<%j!sC$EQ1@f0Q!sa%P1z!sa$Pg00UYS3kQ1@Q3jO2!sh'Q3g!uI$\5!vO&!s~,Q3f!t?$!#ML&RQ2FfRO2S3l!s;'g01]M!#[]%i2Q1o!t;$Qg01]bS3m!#W\&E!sk2SO2S3nQ2LO3i2R1x!s\$RfRQ3k!sP+3lO2O4!#Nj:!uo%3Q2!ty$KO1O6fNO6O5O!uM$IfoO6!w?0!sN$IO2Q3jO3Q!ti,D!tl0!t;=C!t;+MO1O6S3o!#VU+TQ3c!#jt$!w_'M!td%!{I'I!zU%pO!#Fc-pQ27g01^<S3qQ1<!{f,!#4d%O1S3rO2Q2]O2!sZ$UQ3r!y-%!#YH&fS!wg$?Q1v!s+$!uC03o!w4&TO2S3s!tz/TO1Q!t\6!#]o$!{g&T!|e+T!|e't!tW+!sR'!t[-Kg01^\S3u!voJBO3S3v!vr&LO1O6Q3nO3S3w!tv,S!vr/!|:$JO2S3x!vu&H!te%y!u?0yQ27Q1vO1S3z!uC+S!uC+S!#>p${O2S3|!vw,zO2S3}!}&%~f!|w-!}O&c!$HF-;SS40!$Az&4!s'$2!s2%3!}v$!#cL,40!$BM,44O1S45O1S46!s7%7!~H'Q!#~2%!we+1[f0!yT048!u]/48!u&$Q!wZ$!u/%!~F%!#3%,!um&N!w:0!t98!t<%1[Q!u7%47fz!v%$49!{%24!#Nf/4:!tS;!#r\&!wl$!#r_,!s6&2!zK3!tQ$!z7/N!}00O2Q!tY5;!tY0;!tY4fl!tB,I!tR%!#7[-D!uf0{!uf%<O2S4=!#7[2O!#7[0Op!#:^%!sg/|!{s&!uO-W!uO2W!uO2F!wT%!sk-}!x{&!u^%L!u^%>!u^0>Q!{=-W!{=+W!}Z&4?!uv+i2S2HGpB112S!#95$S4@!uN0NQ4=!uO/N!v6$O2Q4<O2O3S4A!#3e%2!$E:$!#yc4p+01Qf0O2S4Bf1O!#yi61!#yiCS4C!#yl>p+01Rf0O2f2!t#%p!#7'%!#yr$!sE$!wl'1!#yx-!wN'Y!wN2Y!wN2HO3S4D!wQ1p+01@!wT+f2!tv%E!wQ0E!wQ/Y!wQ+Y!#7e%!wN,T4Hupd!te$Ti2U3Hat!s3$U!w]$LS4F!vz;P!vz%GQ2!v{4m!#oV$O1S4HO2S4I!vb=4B!x0$!vZ'L!s\%J!v]+Q!xk$!#o=%4K!$Bh+1_7S4L!vh,X!vh2X!vh2GO3S4M!{;2!#_2&4NQ27Q2!tJ$OO2S4PO2S4Q!vo-P!#7-$4R!t,/!vr$X!y@'SO2S4T!vx$S4UO2S4V!tm44NQ43O2S4WO2S4X!t/-WQ1cQ14O1S4YO2S4ZQ!sw%[!#8U%!s<%\O2S4]O2g01_bS4^Q4QQ4UQ4XQ4]g01`KS4_Q!$;1%TQ1@f0!#@N$!s4%!#s|$a0S4`Q1Tf1f0O2O1i2V1y!sM$V!sS%S4a!u%'!s,'!#Bz$!s3$O2S4bQ4PQ4Wg01aNS4c!t@'!s%/[!tL0!s19[!sS&!t,$g01b4!ts+bWQ1[!tp&4O2i2W1m!s]$W!#=h$S4d!vk$N!tj&4NO2S4eQ4OQ43g01c;S4f!~E%!s%&27Q27!tX;?!sm&!#>{&!v#'gQ21Q43!t3'!x%$hO<S4iOBS4jO<Q4^Q!xc$Q4[Q4\Q!wE=4aQ4RQ4ZQ!vN_4d!w@%Q4jQ3zQ4YQ!u\N4gQ1vQ4Y!uD'YO2O<S4kOBQ4SQ4S!s>'!z6$lO<!uCA1UQ1U!sY&1UO2!t^'kO<S4mO6O6g01c`S4nQ4MQ2PfLO3S4o!{5&2!|p$p!s4'UQ4D!s:&q!$3j&S4rg01dQS4sQ1dQ1eO2S4t!#Py%1dO2S4u!sf&1eO2!s?'f!sf,v!s/'w!sN'!s\$xg01e9S4yg01eUS4z!t,%f1O3pB0000i2X2H!$]N$XS4{Q4xQ4y!si'fO2S4|!$5Q'!sI$}Q4nQ2Mf[!#Om%S4~!uP'!s;$O2Q!ub/2Mf]!sP&!$6O0S50f2Q3kg01f9S51g01f_S52!u2'O2Q4ueS53O1S54Q4v!y]2g01g@S55g00HfS56g01g`S57g01hLS58!sI%i5S59!sW$wO2S5:Q!s?+^S5;!s1%jGS5<!x|$7O2S5=Q!sX&tO2S5>O3S5?!s9'sO2S5@O3S5AO3g01k0S5BO2Q55Q56Q57!t,%!sT'uO2S5C!s:';!s+$!t++rQ1sO1O2S5DO3Q!s{%EO3Q5BO2g00HFS5FQ56O1O3O3S5GQ1o!s5$g00J2S5H!st$H!$e[$JPS5IQ1@f4O2S5Jf2g00JnS5KQ1@O1O4S5Lf1!sT%Q!sO%5O2S5Mf3Q!sJ-NO4S5Og00KLS5P!s=$g00KjS5Qg00LNS5R!s;'M9S5Sg00MXS5TQ5Tg00N8S5Ug00O`S5VQ!sQ&Q5SQ!sG$Q!sB$PDS5W!u%%QRS5X!v#$3O2S5Yg00R5S5Zg00PoS5[!ty$!sG%!#I/%2S5\!s9&!#Im&2S5]O3S5^O4g00AFS5_O7S5`g00ScS5aQ5TO1Q5Q!t]7Q!tt9Q!to'R\S5bQ!~O&S5cg01k\S5dQ5\O4Q!t7%eQ!t2^Q!u[&]Q!t6%!|[$5fO3S5gQ5Z!ua'!xA$h!tA+i!tABg00NXS5j!t]Vc!tD,1!tD$k!tD+l!saBkQ5d!u=&1c!#N+%40Q!#NN$O1O1S5mO2S5n!sx+oO7S5p!uC,!u#WY!u#$[!vj-^!s/'!tY$4!yq$qg01lCS5r!s?-!~G$sQ5k!|k%tO3S5uQ5qO3S5v!tr&!tbY!tM%v!t7'YO2S5wO3!tx-\Q5hO3S5x!t6+!w\Fw!vW+yO7O7O8!s$%g00TE!sd,!zh$zg00Tgf!#6\&03^S5{g007=S5|O2Q1EQ!s6$V3f0f2O2Q5|O3dg00V!#;I$Uf1O3O4S5}i2Y4__ffpB212Yi2Z8__varmap!s8$Zi2[5__wit!s5$[i2\4__x1pB012\i2]4__x!#?E$]i2^4__x3!s4$^i2_4__x4!s4$_i2`4__x5!s4$`Q!#850Q1Tf0!#AV$2O2S5~O2S6!#e[%!s8$61!#E,$f4!|P%62f6O2S6!#}W+!s6%4Q1Wf6Q5mO!s\$5!sE%f4!#Gp'f5!sO%6!#G]/7!sU%7O2S68!yh%69!#KF-69!xT$!sg%8O2S6:O2Q4\!#;62!s+212\!s+$]!s+$^!s+$_!s+$`f0!#H=%^O1O1p+01E!#IU/MO3Q2Mf^!#F2$^O1f<fBfNf|O9S6;i2a7__arith!w]$ai2b6__sat4!s6$bi2c!s6%2!s6$ci2d!s6%3!s6$d!sL'e!s<%5!s6$eO4Q4Ve!wi$T!s+$Up+01Kf1fqfpO8!s9$Sp+01Lfrf2O7i2f1H!s<$f!#Q,$!#UZ,2!#UZ'4=Q4@Q!#R?+2Q!#NC64GQ22!#N72l!#N7'6<O2S6=!#N7@2Q4JO3Q!#Mm+Q!#Mh5!#M2%2O1S6>O2S6?O2S6@!x[-?!#M2$6A!#Di$6B!#Lr$6CO2S6D!sw7!#\u'40!#:V'1S6EO1S6F!s2%GO2S6HO2S6I!t9-H!#3D$6J!t9&K!yk$S6LO2Q4^Q6@Q6CQ6IQ6L!#F;@!#LM04bQ6?!t'$!#HiaN!s%$eQ6>Q6G!#HiQ22Q6G!#Gv%!ut%MO<S6NOBS6O!#K/$!vx$Q!uk$!uUA6AQ6J!uDc!v1%6O!#IO+!#JF&!#J;$mO6O6Q4oQ4rQ4tQ4wQ4{Q4}Q4~Q50Q!#Eu6Q!#C8+Q5OQ!#B-%!#>f;`!#?0C!#?RD!#>YBQ!#<^nu!#;$%!x,%PO3S6Q!#<#d6QQ!#;t'!#;f+!#;9/Q5zQ5}!#:1$!#9}$!#9t$!x>$\!s+$]!s+$^!s+$_!s+$!#9L360Q61Q63Q!#8W068!uG&R!#81/R!#81$!#8$cQ6;!#7:$!#6b$!#6~$!#6t-!#6j'6D!#6jM!s7$ff0O1n2001000010211000!s'$Q3hfKO6Q3xf0O6O4Q1DQ3wQ3~O2eQ!#o\1G!#4A$SO2S6Tg01lfS6U!sB/O6O4g01n6S6V!tR$Q3v!#l]%6TO1O4Q1=!#V`&6!#]h&2S6WO2i2g1q!t{$!#w7/!#zP%Lp!#r~&NO3S6Xf0O2Q6W!#7V%gQ3uQ2?Q6XO!$Z]%Q6X!#zv%M!#zv/N!ss$!#f='JO1O2S6Y!#zy-I!u[%ZO3S6[O2S6\!sy$AQ6[O1S6]!s4$BQ6XQ!sE%^!s7$C!s7,_Q2D!s4,`O2S6aO2S6bO2S6cO2fjQ3uQ6\Q6cg01oJ!sR$XQ6[Q3kg0215g022E!uC$O2f0g023RQ6X!uC%6YQ6Z!#q[/DO3S6dfjf1ffO8O6!t'$]Q6bg025?!uk+!sa'!sQ&bO8!sO$^Q6a!$hQ&!$he;1Q1Q!wO&!sr%p+01!~5$e!$hz,!x8$fO3g0270S6g!st$!x8%:g028>S6h!sl&Q!sg$p+01SO3S6i!x=%h!s7$f0O2O3!${R$3kQ1:!s?&T!t5$=f!$C5%!yA%f0!#_|%!sL'RQ5aQ1=!#f\$n10112Q00021012200i2h2q!#8,$hQ6g!tk%Q!tf+!ta$O!sn$O3S6j!tf-R!tf%!z-&1>Q3e!tD,Sg029OS6k!#ew%6lQ1:!#?O-55Q1gg02:_S6m!u'$!s8$Q6m!tK,R!v8+TO3S6ng02;mS6o!$N-$!sY2!sE$==S6p!sE2!#hI'!#Ms%!s=1l!s=26mQ1kg02>LS6q!sB,F!u+$O3O3O3S6rO3S6sO3O3!tQ/!wZ%6k!tN'S6t!sE6!u4+S6u!sE6!u4,6r!t='vO3i2i1b!wl$i!w-1Q6o!w%'w!w%7Q!tS-!w,$!u-&6vO3!sv9p!sv'x!svBu!t#2!t~&!t%0k!sd3mQ6l!s40w!s40x!s4+4H!s='<!wa/Q6q!#FI&!w\1!s$&2!xz$i!u=+f1!s1'1O6!sB'o!sB,o!sB3k!sB,k!sB+!#GH-iQ!}U&!#nF$!}U&S6y!#9z$MQ1>Q6y!#G]%2E!sJ%4f3fof2O5!$]mR5!$'I'T!$Zu7!s@$!$tq$[Q!$Zx25O3S6z!$Mv06z!#=C/z!#On%{!$Z{4!sB&Q1UO3S6|!$]s5O!$`4S6!uE+U!uE+S6}!uH3U!%BD$!uH56O3S6~!w7$7!%&;+Q6~O2S71!uN-~!u2%!uK5~!uK-72!uK6g02?dS73!#43%S!#48'U!$8%'T!#<1/U!sM$!#<1'Q!|L$74!#<1-PO1O1S75O3f6f5O4!$`gN8O3S76!vT&W!xs<Wf8!vQ9!sf$7!xs177!xs/77!vK:!s?'!uq%!$`jT9O3S78!u1&XO1O6S79Q!$`f2!sC$f9!u4+!$`i/!si$:!u42!$'W/7!$S?&!$`]27!$S3-!$_:,!xI+Wp+01Vp+01Y!xI+X!xI0Y!w:%!xI'!$qv/p!}J&1O3f:f9!xC$!v2F;O3S7;!v2&Z!x=%p!v/5[f<!v/+!$_U/<O3S7<!v/2<!v/0<!v/&!$_I2!s?'!v/%!$]~7p+01\f=O2S7=!tL&!$^+/=O3S7!%%40Q7!$'s/7>!tL&!$]x2!s?'!tL$!$\R'!wS+[!v-$p+01]!wS+\!wS0]!sM$!wS+Y!wS3!$tp%f>f=!wS+!uJ'^!%0R$!uG$!$\q/?O3S7?!$\q9@O3S7!$W;/7!#hH$Q!$\b3!s?'!uT%!$[?<AO3S7A!sy0!$W\%!$[337!$Wu-!$Yk%!vM+_!uL$p+01a!vM+`!vM0a!sM$!vM+]!#4E$B!vP/!$v~%fBfA!vP%!tz1CO3S7CO2S7!%/T'!$U',DO3S7E!u2&!$Z%2!s?'!u2%!$Xd:EO3S7!$X?%!$XX37!$XX-3J!us/cp+01bp+01e!us+d!us0e!sM$!us+a!yB3`!up&FfE!up+!tg-GO3S7G!tg&!$WK;HO!$Rq-!$Uw<IO3S7H!sQ/V!uB,gp+01fp+01i!uB+h!uB0i!sM$!uB+e!uB3d!uB&JfI!{^/!tO-K!tw1YQ1DQ3ZQ3[!tU,!sp$jp+01m!tU+l!tU0m!sM$!tU+i!yf%I!tX/h!#;,$JO3fNfM!t[$3]Q3_Q3bp+020fQfPfIp+01MfOfEO7Q!#a6$IO!$KH&I!}R/QO3O2O2g02AK!uL$=fR!v&%3S7Kg02A_Q1!$:W'=O1Q1K!sH'6!s^$B7S7LQ7KQ2WQ7!$PP$7L!sq&S!u$%3S7M!sE$MO1!v,+21!t~$p+023!v,'22!v,/!sM&!v,+o!w\3n!w\&TfS!w\+=fT!vY%3S7N!#fS$!w=$!u9'!#P{80Q1Qp+025!#Pi,U!#4`$!#9eD1O3S7O!#9e$26!$rC,O!sh+!#5z%27f!}\$!wN$P!wN/2O3S7P!sV%!#3$03O3S7QO2S7R!|Q34O3S7S!z5$S7T!#kj%R!y7%UO2Q6|Q!$AA/!$A;%6~!#5>/2:p+029p+02<!wO+;!wO0<!sM$!wO'28!wO227!tB%VO3f7f\O4i2j4LRa'pB112ji2k4SaL!s4%ki2l4Sa1!s4%li2m4Sa0!s4%mi2n3C!s]&ni2o4Hr!s4&oi2p3H!s3&pi2q2a'pB012q!xD=!xf&!xG$4!xG-T!xGJ!}C%3S7W!xJ&5!xJ-N!xJ4!}x$l!xM+OO!$:b0lO3S7X!xP6!~W$O3S7YO2!xP2!{K%3S7Z!xS&[!xS&Q!w7%\O2!#494!|9%3S7]!#4?,!$Lf0!$I8320O3S7^!~i&BWS7_!vs=21!vs&;!v-%!sN'!wN+f0!w0&\O2S7`!#Qa%Qf!wG&!ug%2S7ap+01e!#Ob%!sl&7a!sb&[!wl-!t-%!sb'nO2S7b!t>/!sC&f^O2S7cO3!{B,=!z}+?!{B+>!{B0?!sM$O2S7d!{E&;!{E3!%Sz%!xq$f_O4!%Ak+!u--bQ7`!u#:oO!#s1$Cf]O2S7eO3g02C3S7f!sR,C!s1,;!%X4$f0f0!w4$!#\@6r1!#Ri$r!t4+20O2Q7cf0!vn&!s:%f^!tb&!s5$1f_!#]|$!s7'2f`!#uQ%CfaQ1C!vW,@!v:+B!vW+A!vW0B!sM$!~s+>!#:K$g!vW/!$q7$7h!vZ%8fbO!#|P$2Q7_!tP&3!#a<2!uE'4O2Q6f!x:/A!tf+!$cv'2!$cv/2!s_$A!ta+?!x73>!x7,9f1!x7$12pi2s3ar!#3U$s!tZ83O2S7iQ7iO!#Qf'28!ts$!~8&Q1Dg02CPS7jg02D_S7!t>$A!vI/8O2S7l!#Y_/1[g02ElS7m!uh%1g02G=Q19g02Ggp,4RN!$k^%7nO2O!#_%/6h!t$$g02I4S7o!sg&!#_{2g02JDS7p!sE'!#`'3UO!#[,/S7q!#[+%4Q1DQ1@Q1YQ7jQ!uF%CQ!$Hq%!uL$Dp!#8d%1\O2Q2;O!#ZN%2Dg02KVS7r!s3$!$Rv$2:Q2<!#L}%4!#nY,0!t+,AQ1[Q7l!%<\5!#zH$!s%%6EO1S7s!uB%S7t!s/%!s5'u!$:Z$1gg02Ll!%d\0!$1r+7vg02N:Q7vO1O2!ut/wO4!#Go&!tf+B!yt/9O2S7x!x42Q!x/%5O1Q!wo;CQ!wj%5!wj5Q!we%5!we&!wH@D!wH0Ep+02;O2S7y!wK4EQ!wF%E!wF&;!wFDB!u@$xQ!vc$!v$%!}3,!{%$!}8$D!}3+C!}30!x}$BO2S7z!}6&@!}63!%\S%p!#?[&6O4f!tO-DQ7y!vx97!vx>E!vx&7!vx<7!vxGG!vx0Hp+02>!{B6H!vu&H!vu&>!vuDE!s|,Fp+02<O2!w%0!tY5H!tY0Ip!vX$2S7{!t\4I!t\&I!t\&?!t\DF!t#,Gp!#;@$!t\,!x],!tx$!yu$H!x]+G!x]0!v@$F!#6j'D!xZ3C!xZ,>p+02:!#Hq$!u`1J!u`0Kp!#7e$S7|!u`4K!u`&K!u`&A!u`DI!t#,Jp!#:I$S7}!uc-!$cX$7|!tc$!~N&!ua&K!ua0L!sj$O2S7~!ud&!$gH$80!ug/!#zG$81O3S82f0!{/9>!{/-S8!#oB/!w@&!tz$!xb$LO3!{A&>!{A<>!{A-S84!{D8!uJ&!#z3/2N!t0%!x,'J!x,3!%Y;%S8!sZ$1[f!{q1!t{&!v8$!w}$NO3S86Q7rQ86!wi&D!wi$S87O2S88O2S89!wr7Q82!$gN$!{{-!$hD/!#pG%2K!v+&=O1O2Q1:!w{,82!wp/BO2S8:!vK&!w&-f0O1Q!vB;!u^'!v=/DO2S8;!un-!u73S8<!u:/Q8:!u;$S8=!u>$S8>O2S8?!uD&iQ7_Q1?!$$o12!$62$8@O2S8AQ1?Q6V!uA$!#KN-2BO3Q80!$X1&!#A|$KfnQ1vQ!$%D&!so%O6!sf&K!sf0AO3S8B!|y2I!xm+G!{6%CQ3zO4Q3u!uL,!vg7!wV&L!z\2!vy%S8DO4Q8?g02ONS8E!}D&KQ8:Q8DQ80Q81f6g02PcS8Fp!|[%!#M%&!|k,Q4n!#Kg/CO3Q2PfEO3!$T<0!sI-DO3S8!#\@$!$/6&!$520nQ2Mp!#cL$!#M1%!$U=%!s;&!$U@3p!#gf$!sy0!t#&54Q4vp-!#5$$!$6#1!$SB7xO2S8H!s:'!$Tf'2QHS8!&91$2R1!s-&R!$Ot&8J!se'vO2S8KO3S8L!sj'!$T7&!se$Q8JQ5>O3S8MQ5E!wO%N!#;5$Q!$U$$!$T'&!$7l+H!sm$!s+/IQ1@f6O2S8O!$SQ-f2Q5JO4!$Sy+!s?%f6Q5MO4O4S8P!$8_C!$J2E!$Q>'8Q!$Q>`!$O_-5O2S8R!t$+S!t$aYg02S0S8TQ!$U$-4!wr$UQ5tO3!t8+V!u:dd!t,&6EO2S8W!t$+X!t$`8UQ!u5+8WQ8R!u&-Y!t$D!$;P9lg00S?S8Z!sE7f8O6S8[O7!t+,!x,F!v~%YQ5\O3S8!y2'O8O8S8]!$<'`i2t4__x6!s4$ti2u4__p!$OM$uS8^!~592:Q64!#Ye$f!$M4$Q!$Mn-4O2O2S8_!#W]$W!&+j&8`!sY&7Q1[f8f9!#on&29!&#V$TQ1UQ1[f6!sU%a!$b318b!$=&7!$=0C!s+$!$rm$uS8cf0Q1Wp+02AQ5mO2!#66/IO3S8d!#5E%[O1!#8q%S!#8q%S8e!s_%!#7D$O!sG1QO2S8ff6fKfwf~!#R|'9O=!$>WFi2v4cstr!s4$vS8g!%,N0T!#=&/Mp+02!%-{'2!$}E$8h!$lf'S8iQ1bQ!&Dk%8O1S8jO2S8k!#<n%KQ4L!sz&80!$Le$8lQ8kO2S8m!s?,4YO2S8n!s?$!$Hx@8lQ8n!$Hxb80!t\$kQ1@Q80!$kQ-BQ8kQ8k!sB'!tv$oO<g02SWS8p!%%C-2!%%C$S8!s912O3S8rO2!sQ'@!#<P+Q43O3S8s!s>46GO3S8tO2S8ug02T>S8vQ8qQ8rQ8sQ8t!v1$!$M0$EQ1?O1Q27!sk%O!$}d$?g02TfS8w!t%+!$#U$!wl%!%vp&1f0O3g02UC!$s/%!#a[$!$tt&8x!u9&!tf+!$rB&p!#HM+y!$r?%4h!$oV%!te;!st58y!$Nr%6MO<!%7B$mO4Q8uQ!#?z$I!#?z1I!#?z&8GQ2PfF!#?m=EO3S8!$1j%8{O2S8|!#?s6sQ1dQ!z_%}Q!$os'8jO!$os&!zv%!~c%~!s/&90!$o6%!$o^$8j!$o^+!vW$XS91!$oX/!yL$9!#3Y+!sI$3!#AA+[!#AA6[!#AA9!$o^&S94O2S95!#4<-g02UfS96!sQ&\!s~'!%Gp$1@Q2P!$2/$97O1S98!s<'!t#+1[Q1]Q2Pg02VGS99!tB2O2Q94!y=%!t=&VdS9:!sL0Q3kQ51g02WK!vd+!t~%;eS9<!#6v$95Q1WQ9!$_C$O2g02X1S9=g02XMS9>!sw&^!ua+?eQ9?Q96!xR0MO3S9!$#u%!uB,!sG-NO3S9A!uK+Q99Q9A!u?'2U!s3'S9B!uJ,Q9:!s>%Q!tz'!wF%9B!uD%9B!v$+=Q9>!t>0OO3S9C!sz&DeQ9Df0!y>$xf9f0f!${\&2S9EQ4xQ!y$$!s5$Ff:Q53O1S9GQ8~f3!s[&>!s[1H!yk$|!s['If?!s[&J!#G+$!#;x8!s%555Q56g02YbS9K!#GF0~O2S9L!s:1}O2S9M!s:1|O2S9N!s:1{O2S9O!s:1zO2S9P!#GI&H!#G[,@O3S9Q!$?w,3!#H{,!$u'$<!si$c!&]#$2!sY&R!#H>3!t8$2!$?C$9S!sE39LO3S9T!s=4!y2$U!s=&!tq,!s|11yO2S9VO3S9W!tj':!ts1=Q5CO3S9XQ5>O3O3S9Y!uK1BO2O2S9Z!#KX%9ZQ!$w$-9[!#J$>!#J-,;O2S9\f7!#J-,4!#J:0!sS-9O2f5!$w',9]!#JV-!t&4<O2S9^f8!sv-<!s2-3!sS0:O2S9_f6!sG,O4O4!#K@C!$s]92ZNS9`!#HhUfQ8TQ5c!#Eg&6S9a!#FWH8R!#HH+!$qt%f!$xO,!%m@$9bO3!s;'5O2S9c!#Hn'O8!#HmC!s=9!toLW!to<16O2S9dO3S9e!u&,44O1S9fO2S9g!tuMg00O<S9h!wBV\!to$q!$spH!sS$6P!te'7S9i!#MP_9c!xh0S9j!suC!#Okb!#Nc&!y;,!w7$kO2S9l!$b5%]!t]+m!uTag!uT2n!uTDX!uTgRQ5f!uA%9l!xF+!tGB!#Q^Z!#QV9>O6Q5o!tFE!s|Q?O6!uwB]!x/$!%#L&12!s%f!#v%-!s%J!#vB0O1O1S9o!s93!s$US9pO2!}2+!#UQI!y%%\!$jS&g02[2!s?$!vC%dO2Q19!#3p,!s$%S9q!s1'!s5%r!#Ur\!s+$ti2w4__x!$hX$wi2x4__x!$hw$xi2y4__x9!s4$yi2z5__x1!#HO$zi2{!s5$!#VL${i2|!s5$!#B$$|!s+$ui2}4__p!s:%}!#AuM97g02[US9s!#J-&t!#V\,!#EA$!#<A$u!#Vg$!sM'vQ!sP19uf;!sF/w!#P0'f3Q43!$4H&f3Q6GO3O2S9x!s8&;!$2n%!s3$4Q1[f8Q67!$4E'[f:f<O2f7O!$3`%f?!#Im%y!#Xc%<!#K3%[f!$K3$!$Il$!sQ$=!s<$f!$Ia&fFQ1Wf=!%$p%Q1DfHQ1Tf=Q!yo$!$5B&1[f<f=O2!$o8$!#MK+!s+5S9z!sA;!s+>!#YZHw!s+$x!s+$!$\G$z!s+${!s+$!#G_$u!s+$}S9{!$FL%!~Q~Q!%3y$!}~g!%r@19!&-$$U!#K<$2Q99!#KO/WO3S9}!#M0%!#O'&i!#Md'~!#P\+!s;+:0Q2UQ!s['2RQ!$rj$i!tK$9}!sU/6p+02a!t6%2!tP$!tl/!#TZ%]!sP1_O2f9f<fDfWp+01Fp+01Hp+01!$Fd$p!$VB&!sS$Gp+02bOJ!#]S$i2~!%+b$6!s6$~!#]K%302zhpB2130!#]c,d!s8%Q!#]L1Zp+02X!#]L'V!#Sb$!zj'ei312H4!sa$1i322H3!s2$2i332H2!s2$3i342H1!s2$4i352H!tE$3!%-G$!%4;$!#_B5!u%%i36!u9%7!sZ$!u?%vi375Hoff!so%7O4Q8m!$v8&81O2S:1!#s^+!#zw$:2O6S:3!#`/0q!ud&!#`/,CO2S:4Q27g02\2S:5!#{O8?!$'X=M!#s_%!$6~&!#{=4!$+w$!$'X,1!zZ$:6Q8h!~x%8iQ:!#y?+K!%b]+8:Q!%YF02:O2O2S:7O2S:8!sL$!uM$:6Q!%cs+!#bL%:9!#3~':9!#ay$::!t7/PQ1q!#^l%!v;+:4Q4OO2!y+&:4!tN3;!tN%;!#c`1:!#6$'Q:<!t:&=!t:'+01m!#^$$!sW$!#a4$:>!%b$-2D!t73<!t7%?O2S:@!%b'12!%b'02Op+02EO2S:A!sm3=!sm%BO2O3S:C!#yf%P!#yf/FO3S:D!su,Pf!$NF'2L!{i$3zO4S:E!${~1f3!tK+RO3!ta$!sg%!$ty/S:F!$u_1f4!t4$p+02S!s^&!yb%S!s^1G!%5c2iQ23f5p+02Qp+02T!sc&!$,K$Tf0O2S:H!%5y&S:I!{Z3Tp!$+J%:J!xT0J!vT3BO2S:KO2S:LO2S:M!v'&P!xZ%N!xZ,N!xZ&OQ:JO2O2i383HmcpB1138i393Hpw!s3$9i3:5Hcon!sB%:i3;2WI!s2$;!t~$!%e5&:P!xX0NQ:@!tw%8;Q:?!x5%Q!x5&O!x50EO3!y%-!yn&EQ!xj$!x='K!x=-R!x=2!sX&G!v'3?!yY%SO2S:!v`$N!wH$!x`0Q!x$1U!x`2!t%&H!t%3@O2S:VO2S:WO2S:Xp!yf3!y-%!yf2Y!y-7!t1&I!t13AO2S:ZO2S:[O2S:\p!z93!yT%!z9/MS:]!%i'E2!'6u$:^!|=$!%hN+S:_!%hQ92Vf!%hQ02QO1O!%hQ'2V!tX'1!tZ/`!x\&V!x\0LO3S:a!x_,V!uw&L!uw3D!x,%b!xt&!%hU$!xq&c!|03Wp+02MO2S:d!|00d!s|3E!s|%e!sz%!$%7$:f!|#,f!|#&gQ:d!#6o$!{P+T!s+$!%i-&:h!v}5:H!%hz$!%h^+S:i!vr5:^!%ha-!}T$1S:j!vm+Up!yR&!tk$k!sr,l!vp&U!vp0KO3S:m!v&,U!vp&K!ur3C!ur%n!s,%o!vG%!vo%pQ4L!vr3!$2@$O2S:q!sQ$S:r!vu'qQ:bO2S:s!s?&tO2S:u!vb't!vb&vQ:qO2S:wO2S:x!#:J,q!%II$:y!s4$s!s4&!sZ${!sJ'z!#uz$:|!sk&}O2Q8vQ:uQ:wQ:{Q:}!#v6@:rQ:y!#v6b:qQ:q!#rt%!tU%~!%g#$Q4iOBS;0Q:t!ty$!t5bsQ:s!t5'sO2S;1!t502!%dYB:vQ:|!tTd!uA$;!#xk-S;3!uz&:~O<O6!$5G2L!$5G$NO3S;4!#r'/!#nw%!#sd';5!$5=8a!#Ho&;6!sc'!s>'!#r}7c!sV+7O2S;8!#N:/;9!$5I'!#RL/!#hi%KQ5@!#kL,@Q5>!#i8'!#i++S;:!#i&2IQ1@f2O2S;;!%``13O2S;<!$45-O4S;=!$3ocdQ!%\l+;>!#[yZQ!#[|:5O6S;?O7S;@!t&+!#dYW!$/f'qO3S;A!%[a3Y!s/'q!#fj&s!$0:$;BO3O3S;C!sa&D!#_|&!u$:6O6S;E!#Z+$!#YjQu!s+$!#XQ36!%+U'Uf2O2f4O2S;F!#4T'f2!#4E$;!$N2%f2!#6M-!xg%HO2S;IO2S;J!sS&K!'IO$!#U5E!#TW%f!#O2,!#6x'\p+02RO2S;!#;\3JO!zF$MO2S;!%x9%;O!#6%$;PQ;LO2!$0R%JQ5mO2S;Q!|G&dO1!s=%;L!#QS&2BO7!vX$!%G@D:xepB013;!vj$!%GF+2O!#FV$!u,$5f3O9!sM$8!s+$!s2%:!s_-Sp!$F~&3frf2fpflfkO!sB%!%WX02!%WX$S;R!#K5%:@Q:PQ:QQ:RQ:UQ:YQ!#@{+2Q!#<|:2O2Q!%WK+S;S!#<|82Q:jO3Q!#<Z,;T!#<Z'!#<J$:oQ6>!#;v&;U!#;v+!#;\$:s!sE$S;VO2S;W!xC&;V!#;Q$;X!#95$;!wn$Z!s`'!#;F&6GO2S;[O2S;\!s`'[!xC&]!s`&^!#;F$;WQ;YQ;\Q;^!#;FF;0Q;V!ss$!#:@f;1!%Vw%6NOBS;_!#:5B;XQ;]!tIc!u6%;_!#:5/`!#:50;4Q!#9W1;6Q!#8\:!#8-,!#7PD!#6{D!#6Aa!#63-;CQ6PO3S;a!#5d&!#5Is!#58'!#5-$;J!z;&b!#4g^;N!sl&c!zs&d!#48$!#4'i;Z!#4'~!#4'+!%Tv9!#F6'8:Q27Q:5Q8!&VV&1[Q:8!$8>/;e!#Jj';e!~[&fQ8:O2O2eQ7~fpO6Q:1Q:2O6O:Q3uQ8<Q8>!wg$YQ3e!#P',p+02NQ88O2!s;+!$Xy-N!$Xy/Op!#Lo$!#S6-O!$Xy,J!#No$S;g!wz&:A!$V2$!&MJ$2O2S;hO2S;if0O4i3<1l!vY$<!tb$>Q5{Q1>g02]DS;jQ8!#YZ%2p!$^4,!$ZL&O1!s7'Q87O2n!vr%0020!vl$>!u<&;gQ;i!u]&Of0O2S;k!$V3%Wg02^Vf!yJ$<!%'2+@!s8'3S;lQ2WQ;l!wL$!sE+!t]$=O3S;m!sE$m!vQ2O!vQ0P!tr$!#[x0!vQ/KO1O1S;n!#WE$!s]1FO2!v]/3O2S;o!#TC'P!vM%Q;j!#NI%F!sh$\Q;oO2S;pO2S;q!tL&p!#bj$r!t`/!v`+PQ;q!v`3O2!%1T+!#]`$>O3S;r!#b\$p+02!$?H$!$_?0R!uq&8f!ue&O!zm%s!uh/N!uh%tO3S;u!uk&8e!u_$S;v!$cp-S!uX3I!$_-$;wp!$H>$!u4%!u<%!$HR';xO1S;y!s='Q;w!uS7i3=3Hk'pB113=i3>2k'!zI$>!#C6'p!$h;%;z!#@{%?!'=f&7_!%/r$2PQ1=!z#'!uA$;v!wr%p!#YR%;{O2S;|!uF4!$zn$QO2Q!tw,f0!tv7!zi$2Q3eQ5{Q5|Q5{!t?,!t#3f0Q;yQ;x!sl:i!#ga+!#bh%p+02HO2S;}Q:WO2S;~!sF$E!#<&&!wb'43O2S<0Q:Z!{/+!xH%<!&Lu-!s:'!$F@&P!$Dp%N!$Dp1N!sM%3Q4nQ8dQ2PfKO3S<4!$Dv;JO3S<5!#OQ0<6!#OQ8!$@='<7Q!#OQ-^!#OQ9`O!&407<8!%li2!#Ny%!#Nt1;;f1Q;<!$6z-!#L9E!#<v$AQ;BO3S<9Q5]O3!$3v+;C!s7$!$+p'!#='J!tz,!x01f0!x/$!#Jr%!wB$:O2!%6>&!&Pg,<:O2S<;!sB%!#E{%!#=1/!xX+U!#<Y$G!y_&Y!xl%2S<<O3!#<^F!s+$v!zE/!wy$=fv!&[['!z>+;}!u5%:V!z;+N!#;^&<=!yj1>O3!}T$@Q<1Q1@!#4K/SQ25f!$nf/OO1O1S<?!#6z':J!#6n,p!#ia%<@O2S<A!#jg&p+02Q!}j&!s3$RO2S<BO1!|v+P!tQ$!#cd2SQ;xO2S<C!tH$!#`#+!#5e$<DO3S<E!#<r7S!#6T%!tr+!v,%!$UV+P!#9K%!u@$<Af0!tW%3<g02_6!$hE%RQ;|Q!tL0!$P4$!s7&lQ;xO!'nv-Q<!'oj0!ui&U!t`$!t=$!sB4V!v2$!sB9W!sc$!sB9X!sc$!sB9!yq$W!sB9!#z/&!sB7[!sc$!sB9\!sc$!sB9]!sc$!sB9!y%$\!sB9_!sc$!sB9`!sc$!sB9!#}o&!sB7b!sc$!sB9c!sc$!sB9d!sc$!sB9e!sc$!sB9f!sc$!sB9g!sc$!sB9h!sc$!sB9!{b$g!sB9j!sc$!sB1m!sB&!zr$i!sB%!sV'l!s[$O2O!'pG$!'u~-!s7$!'uw-!s7$!'up-!s7$!'ui-!s7$!'ub-!s7$!'u[-!s7$:!&X\+!'sn$;!s7,:!s7$<!s7,;!s7$!'u?-!s7$!'u8-!s7$!'u1-!s7$!'u&-!s7$!'t|-!s7$!'tv-!s7$!'tp-!s7$!'tj-!s7$!'td-!s7$!'t^-!s7$!'tX-!s7$!'tR-!s7$!'tL-!s7$!'tF-!s7$!'tA-!s7$!&\-2S<FQ<D!#YX&\!#Aj'p+02SQ!#6X+!xT&Tf!%Ye$!#6K$O!#i$&[O2!#8h,\Q;{O2Q:[!#8?'!s<%<@O2!#8G'!s|%!#G}-Up!$dg$S<G!#881CO2!#EN'U!tX&!#oJ'!t`&!#8/'f:p+02BQ4nQ<5!&O;&<H!#@O;KO3S<I!#@O1J!#@O8_!#@O'K!#@O/_!#@O9!#iR'<LO2S<M!#@U0N!#@U+!#@O3IQ1@f1O2!#gnC!&D`\Y!#h,&<O!sVBYQ5dQ!&D3'O7S<P!#X@'<P!#WBB!xo$DQ1VQ1Wf0!$;n+Q!'iF&!&=r%<Q!#Vt-!#HT$Hp!#|Z$!#@FF!#J;/!$\{$!xx%!#J8$eO2Q:Lf0O!$3c$fp!$&k&8O!z=$6!#<S$3k!$gB$`KQ<F!xE$9=O;!#M`4<1O1Q;tO3Q;|Q<EO4e!#?2+y!#Ll$5!sx$O6Q;s!tE,Q;jp!#OO&PO2g02aX!&y2+!zD$6Q!$#6$7O6pB013=f4f0f3!&,G%r!#A^$WQ;rO1g02c4S<RQ5{!#NH+GQ8_O2S<Sp!#D$&Tg02cPS<U!~G'T!$%x%!s]/!$$r/f5!wZ%VO2S<Wf0O2Q<U!#JZ%O!#L`/!&En&86S<Xf0g02d0S<Y!~6$!|u-HO3S<ZQ!sw%!~T$<Z!#LG$<\!y#$!t,+i!#GO&D!tp&<Y!$kC$!sI$!$f%'f2f1O3O1S<]!yN%!s@,1f0!'2`$!se'2!|Y$!t0%!}2%^Q<]!sF,3f2!sF0g02dM!tC%f0!#[['0012!s-%!#b~$!$lt&<!#d0&<!#^^$V!s+$RS<`f0Q<[Q<\Q!$on1N!$5`$<a!s902O3S<bO!$on3N!$on&<c!s>46GO3S<dO2S<eQ8vQ<aQ<bQ<cQ<d!$n&EN!sp-!$nx-!#I$%f!$nxP!st/<f!$nx223O4S<gQ<e!#Q1%OO!#Q10!#QX%hQ<HQ!#7#1<KQ<NQ!$k}'!#O~&Q!$kg1aO!$kg+!$C]+!#7'&O2Q<L!$i>0!sG/!$iE'<MQ1WQ<L!s['!$i=%!sQ$b!#7w'ieQ<i!$k72Q!%dM&!$k47RO3S<j!tp0<j!t4'2U!s3'S<k!tt1!s>$!$k41<kO2!tu$k!tu2!t>-SO3S<l!sz&meQ<m!$k4$9EQ9IQ9G!&A42!%20+AQ!&^]7?!$f},@O!zP$n!%1,1O3!#T36!%0^03Q5J!$dAF!$c}W!$_a$!$\\&O6S<o!$[gM!tAW;C!$bm,!#{57]!$D,$S<p!te+!$UPV!ws0!#5@&2O3Q!$So'<q!$Qu%4O2S<r!zB&;J!#z\$!#8d$s!sW-!#l[E_f0!{b&j!#VV$Pf!&R5/2XO3S<tfAp+01N!#;+%!#=@-!$K7&!$va'!#8g1TO3S<u!#9r/A!#CX$Q1[Q!s@1p!#h-%2O2O3O1e!t%$!$K9$!$KK%!s+$!$Ko$!$K?Fv!sP$7!#Xg%f!#8`&XQ5|Q!#:b4GO3S<v!vf&w!tm$vQ:SO2S<x!#:b'eg02dnS<y!$6a/!sa$zQ<zO2g02eKS<{Q<z!&21&!tB%!sY-g02emS<|!s4%Q<zQ<wO4S<}O3!sJ+Q!sE0xO4S<~O3O2Q<Y!u++Q!sX%!s4+!sG$!tw'Q!#>?'<SQ:T!s='p!#mc&6!&EK$!tm%UQ<T!#IF$!s4%!#cr-!#e3,f6O2S=0O2S=1!#d/6!#I3$S!$@B-1\Q=!#I:%S=!#e<:iQ!%BB'QQ!#\j'!%F2$=O2S=!$;A&R!t1&R!#@d'2!'V,&=4Q<>!#\P+MO1O1S=5f8f5Q4nQ<ZQ2PfJ!%%j18d!#J9/!#J68!$~=&!#J3/]!#J39_!#c\7!#cY/!#cV=!$3,'!#J8Y!#IcI!%:#'7S=6!#5u'=6!#4dHQ!#CH+!#Il$f1O!#Ik0f2!uw0!#4$'f0Q1Xf;f:!#c2HO2!#i>,<3Q<4Q!#hK1<7Q!#gV'8^Q!%8r,G!%8r$9C!#>E,<<!s@%!#dx'!#ds-WO2f6fQf}p!'H7&!s=$?!%8SH!s+$v!%8H5;s!%8&+=7Q!%7o6<!'3~$S=8!%/Q$=9!s?,4YO2S=:!%7oE=8Q=:!$&kb<>!t\$kQ1@Q<>!%7o68oO<Q!#Co2!#C]78}Q90Q91Q93!$'5%!#Ci'b!#Ci9c!#Ci7c!#Ci+;7!#Ci6c!#Ci0;8Q1WQ;7!#Ci6d!#Ci&=;eQ=;Q96Q!#A{%!tZ,!#:4$!#CL+u!#CL-!s3%S=<!#CL1u!#CL4=<!#CL$=<!#CL<UO3S==!sz&>eQ=>!#CL+FQ!%/6,9HQ9IQ!%-jR!%&>@IQ1@f7O2S=?!%&+-S=@!%&/+!s+$9\f9!%%H,!%&:,!%&74!s{$8O2S=A!%%}-S=B!%&$+!s{%^f:!s{-!%&01S=C!%&3XQ!%%@h9kO1O2O3S=DQ!%%5/S=E!$BNC!tgb!%%8=2!tg&S=FO3S=GQ!%%&/S=H!#Fk+!$t-c!s+$w!s+$!'PT$!'6c$!'RS${!s+$!$sS%!s+$}Q9{f0Q!$kb-U!$kb4]O3S=!#_w$!~@,o!~n'!#<5'!s8/!sU'!$k\'oO1O1!s=$!sR,6p!#jI&]!#Z>$U!$k\5c!sP1e!$k\']p!&^&&Np!&W0&!t9$_p!&6:%!t9$2h!$k\&!s+$~!#8J+!$kLF!#nK&!t[&\!#?$$!$kL'p!#Fmb!t]$!$j|&p!$js&=9!$js&=5O2S=J!$js+!#AZ%KO6!$jp8=1!$5#%!#Cq&=2O!%t/$2S=LQ;s!#AJ$=7Q=1O!$i]2!$$`%!sr$=LQ<2!#Aw%[Q<2Q3zO2!s[/PQ1q!#X+%!tL+1[Q<0!#JR%6O2S=MO2S=NQ27!+\p:!%ub$!s$0S=OO1S=PO!$[9&8e!#iG$!#W<-=Q!tj+=Q!tj&N!tj$!%}s$!#Zd&O!'LX32JQ:LO2S=R!$iA2U!$_k$[Q<GQ:nO2O3!$^,'!$]u/!$hb,RO!$]X&!$h_7!|`$X!$b}/X!$aw-!$h\7!tA$Y!$bT/Y!s[0!$hY;Wp+02Z!$b'/Zf0O2S=S!$G+&!wr0!uI+!v6$PO2S=T!$%4-!$kx$=UQ!wS-=!sc$!#Of-H!#ID$!v0&V!we%V!we,!$GW$Q=U!#E7%138!s+$9!s+$:p!$hG4=W!w^0TQ=RO2Q:MO3S=X!$I;4!tG%Q!wQ+S=Y!$gv8MQ:e!y8%T!vM$!w_0W!w&/S=Z!$g^8N!ut3F!ut%p!x\3!x#%!x\0S=[!$gU=O!t$3G!t$,!y%0!xG%!y%/MS=\!$gLF[!x{%]!$gL1!$gI:\f!$gI1!'S\$!#O?&\!tU'!$gI,!wc&\!#Sq/R!$l|-\!ue&RQ;M!yM&!$g-,!z]9]p!$%}$S=^!z]/@!z]%_!z]0^!ve3K!z]+!$gB%=`!zZ,`!zZ&_O!$g?>=a!vp5=S!$g?2!ve5=]!$g</V!#54$b!v`+[p!y9&!te$c!vc2[!vc0QO3S=d!v2,[!vf&Q!uf3!'}C%O2S=e!$g6+!$g3/!#T]%L!vk/!$pi$=f!vk$S=g!sH$N!$g3$=hO2S=i!vS'h!#Lj%jQ=fO2S=kO2S=l!#9z,f!'8#$=mQ;!se$nQ1TQ;P!sU&o!$RU$=iQ=kQ=nQ=o!#M<AgQ=m!#M<b=fQ=f!#M<%!tU%pQ=PQ47!'&PQ=OQ47!sn&47O2O<OBS=qQ=hQ;O!$RvcNQ;!'Pk&;NO2S=r!$g[-=s!$TLB=jQ;P!vId!uA$=s!#PW-!v]%=p!$gX&<jQ2PfTO3S=t!#YH/!#NX%!#}O'=u!#Z?8g!#O;'v!sc'!s>'!#ZB-:0O2S=w!#Z6-S=x!#QL+h!sm+y!#QO2i!#QO/~O2!ss$!#Og&S=z!#QC+i!#QC+S={Q1DQ=wQ1WQ:0!uC&S=|!#QI/j!tE+}eS=~Q=}!#n72Y!#n7%S>0!#n:8ZO3S>!#SA0>1!#Ql,!s3&S>2!u'->3Q9:!sA%!t|%>4!#Qr+>2!#Qr$>2!u+'>5!#Qu5[!th+6eS>7Q>6!#nCF!$k048K!$k0%S>8!#nY'9KQ5DQ!s7%!%UJ,>9!#R28!#n>%!%x5';<O4S>:!#PTB!#mXD!$kTE8U!$&M&>;!$jPe<9Q5sO3S><!$[C+<p!$j%$>=!$E5'!soE>=!'11'<9!#a''!#n]c<qQ<r!#8Q/;GQ;HO2S>>!#7U$>?Q1[Q<!$wb%>@!#;l'>!'Gf$Q>>O2!$\>G!#na'22!#na$XfM!#:U%jp!$<T$!&[2$VO6S>ApB!#n`9!#>K7fp!$>V$S>B!#:^-I!{X%C!uB&!&?W&>BQ!#;f1T!#;d%>E!u_&F!u_,F!u_&CO2!#ODaO4Q=l!$]z9U!#H|$<p+02;!$]zHRp+029fxf8fvfrfq!$k#8O!'CY-=RQ=WQ=XQ=YQ=ZQ=[Q!#DS+2Q!#@a:2!$j|/!#@a82Q=bO3Q!#@?5!#@/$=e!$jv+!#?^+!#?9'6>O2S>GO2S>H!w?'G!#?9$>I!#=3$>JO2S>K!s`'mQ;cO2S>LQ1TQ;d!sJ&M!#?-$>HQ>JQ>LQ>M!#?-F=qQ>GQ;c!#=Bh=r!$j]->N!#=7B>IQ;d!tIc!u6%>N!#=7;=tQ!#<f1=vQ=xQ=yQ=zQ={Q=|Q!#:T$>0Q>3Q>4Q>5Q!#8ZE!#7n,!#7Lf!#6wa!#6i16PO3S>O!#6iNO!#6i~!zz$!#6S'6!{W$P!#3r+P!#6SRQ!#6$C!#5L$>E!t;&!#Xq+>Q!#5/n>K!#5/~!#5/+!$l'B=3!#O`';~!$5?/>R!uq,R!#OI%3O2S>SO2e!sg0!#^k$=!&Vb$2Q!s_$!sL%!$Xn%=JQ=KO6O:Q;jQ<Wp!#Xw$!$>=+i3?3NEk!uN$?f0O1i3@1s!u1$13@!u1%12r1112K!v~$@Q88g02fMS>T!$>f,!$k1$p!&?Y$7O5O6Q89fkQ88O1!$>u&!s+$>Q!&@'-=Q7w!&@'%1Q8gQ!%M@:1[Q:4!&Cl$>U!ul&7wO1O1S>VO2S>W!%L1->!#ZJ%!#aR,!%Ki->WQ!%KX&::!sS/!%KM6!t=%7vO1S>XO2Q!%J~&:=!s`'+01mQ!%Jc'!%JA$:CQ:EQ:FQ:GQ!%F|-!$Z2$!u>%YQ!sw%!%FC%:OQ>YO!#\RJ>Z!%#`91Q1?Q:_Q:`Q!%?;-1[Q:d!tG&[!tG&!%>c%:gQ>[O!#V?>>\Q:iQ:lQ!%<D1!%;@$!s{%]!s{$S>^Q:tO2S>_!t%$vQ>]O2S>`O2S>a!vt-]!'tK$>bQ:zO2S>c!sU$|!sU&d!#;b%_Q>`Q>cQ>d!#:6A^Q>b!#:6c]Q>]!#Qu%!tU%eQ>XQ1e!#SjQ7vQ1e!sn&1e!#Sj%>f!%:+'!%;AH;3!t_&>e!%#7~!%#7G!$+%9;?!$;BC!$Nf-S>gO7S>h!#;{B;E!#;CF;DQ!'j/1Y!%ie%7uO2O3S>i!#;Y^!%6a>f4Q1Wf2!$P6&>jQ1qf!%>'$[Q;K!'fF'!&[%$S>k!#;iI!%$V6L!&TN$!|;%lQ;O!#8h%Up!%SG%>m!$#N+p!%$`\>a!%5e~!%5e,!%5U-!#4s;2Q>\Q;SQ;TQ!%4G->^Q;VO2S>!#_x$X!}]&oO2S>p!sJ'bQ;[O2S>!s4$;]!sJ&r!#3X%nQ>oQ>qQ>r!#3XF>f!%1c'!%2xH;`!}l~!}lR!|xla!|x+!|b{!|Q2b!#Cu%!|GX>lQ;cO2Q!|#kp!%1a~!%1aM=Q>VO2Q!%1E&;fQ8=O!%1:7O4O!#G2$;!&cf+Ip!$]T&KO3S>s!&`c-fi!s4-1O6Q26Q>sp!%#}$fm!s/%1O6Q73Q>s!$\c%JQ25Q8CO1Q8@O!&xw+=O4ei3A2PD!us$Ai3B2SL!s2$B!$Wg$n2!uQ%000121!$We,fi3C2H!s^%!&Eu%n21!sR6212N!sX$pfaf1f5O7!vv%!#FS%3!$u#$5f0O!#JC$5!w+,!s0%n2002!&}r$!w7$1!&yr+!'&+-7e!&{N-!#J5$p!%-\$!u{&=!%15/>!sM$O2S>t!#IE%:O!%181!+tl$>u!vP%4f^!&c`+012QQ7`!tH$3k!'$p+eO2!u>%!#LC%p!sQ$j!s+$!,lr$l!s+$!+=B$n!s+$!+Yo$pfUf0fSfIfEfAf=f9f3O=!s@$!$`B'7NO1g02gl!'5n+UO3S>v!'0]/jO3S>w!%4F+HQ>vQ>wO3S>xQ2WQ>xO1S>y!sG/!su+VO3S>zQ7WO3S>{!sT${O1S>|Q1q!$NB&!sU-W!$Jo,p!'16%>}O3S>~O1S?0Q1DQ>~!{},!#gA&fWO3S?!$18%7X!#MV'7X!s9%?1!#^v%?2O2f0Q>~g02hL!tP6XO3S?!tS1mO3S?4O3S?5O1S?6Q1DQ?5!tS6!sb$!'P%%!'2w,7Y!tS&!'~D$?8O2S?9Q3uQ?5Q?8f!'@$&?7Q7YO3S?:f4g02hfS?;!t$%!zW-!';K:9!'6&+p!'?v$!&#W%=p+028Q1Zf!'yB$!#b'+1h!t^%<O!';zI2O!'WK%!'3K&RQ2Fp+01CO!'6V2<f!+R,%!#7'$DO1Q7QO!'6F+7SO2S?=Q1TQ6{!$6#+!&jl$2Q7!vZ$3cp!+Zw$!so,HO!'<n,7O3S?>O2O2!tJ0Ap!%6M$!}Q,A!'UZ&!ut/!'RW&!$/N&BQ78Q7gQ27!$4,%7hO2O1O4!y<'=fdf:!$fH&!yJ/eO3Q7;!ux+32Q7<!wD'fgf=O3i3D2E!#Mx$Di3E1E!s1$Ei3F3NEa!s3$F!#N>,Si3G3LR!s?%Gi3H3SaL!s3$Hi3I3Sa1!s3$Ii3J3Sa0!s3$Ji3K2C!sY%Ki3L3Hr!s3%Li3M2Eg!s2$M!t,$Xp+01n!yqC!$U#'f1f0O4S??!z%&!,g&$7b!yw/;Q1Z!sW,2f1O4S?@!w93k!z/%A!z/J!sw,3f2O4S?B!z?+>!z?1FO2S?C!zB2?!sf,4f3O4S?D!zR/G!ya-Q?DO3S?EO!'>$4!sk,5f4O!~e$!#k:+!sK56f5!sK%G!$>B1!+r{%!tp'!t/77f6!sb%!'M&-!{n+K!{n/K!u3/!sg+8f7O4S?I!$YM%!t9%7z!{o,D!sR,9f8O4S?J!|#422!|#2E!wW6:f9O4S?K!$/C-Ep!${c$!#;D%A!ue$!|\+!#;K'@!v#%!|h1g!t%,;f:O4S?L!|x7h!$\_6f<f;O4O!&6?'Q3@!v:6=f<!sK&!#6TMJ!'EX,j!ztB!'Jl'K!'EH,d!#5p3L!'Jl,eO1Q!'J_%!'JG$!'J/'g!yD&!'J+'!#~O%2M!s0$!'J+%!v]+7!u^,FfE!u^$!vZ'76!vP6GfF!vP07:!vP6HfG!sK-=f:!sA,IfHO4S?M!#pR$3D!#4}$!#4v+2j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$pfj!wOCQ!#3{'M!wP-m!#3FJ?@!#37'N!w[-g!w[4OQ?B!w\+h!~w0B!|[$!~t'?E!~Z+?!,3}/j!~=3!~_'!'I@,l!x2+lO1Q?H!x20Q?IQ?M!{[6Q?J!{\8JfI!x20!u%,K!$e;/!sV'KfJ!sV%g02iFS?N!{o+O2S?OQ?L!sR,Lf:O4!s5/KO4S?PQ7f!t/$O!$'X%?QQ?OQ?Qf0f;O1i3N2!#Ru$3N!~,-O3S?R!sr-O3S?SQ?NQ?QQ?R!s%$S!t#$HQ?!%&R%S?T!sD$Tf0f<!#I,$!sy-O2S?UQ?UQ3kQ?TQ?UO2O6!sh+Q?Uf;fLf1O6O6!s>&@!tu$Sf:fKf0!s<$!w9&LQ?PO3!#OI$!#KA$E!s+$F!#H4Li3O2z!ul%O!s8$J!#L'$i3P1p!#jh%P01012112K12Pfhf^fZfVfRfNfHf2!sU$:!tQ9!#PM'B013G!s+$H!s+$I!s+$J!s+$K!s+$!#M|$M!sV$X!s+$P!s+$K!#N6'!tX4p!'ad&]f{fwfsfofkf]f\f[f4!s\$=!wB&DQ2WQ?:O1S?VeQ?V!$2N-fYO3S?W!{S%!$2K3fZO3S?XQ!$2H-?X!$2H,!s3+!$]3-!s;&Q9;!$2?+2VO2S?YQ1WQ2V!sZ&!sX%g02idS?Z!,Z6&!sI$PQ1UO2S?[!sh$!s7$2c!}r%!,VS$!se/jKS?\!,W4'9!%#0%!$U`-f]O3S?!'TK,!sb+k1S?^Q!sA'!sb+2fQ2e!uJ,9!,UB'1@Q2k!t+$6!#?o-P!$b;4!#Fw%!$b;1!,4V&S?_O!$V~,!s=,`O!$bP5!,54'!vq0!sc'!,4H&S?a!v]%?a!w$0Q?Z!sP2Q!vw0!sn'J!sn+b!w1%?b!w10Q?\!sP2!w31!#@i+!w,1Q?^!sC3!w/,!tK'!,4b'!s5+!wE0!sJ1!s_/!,4S+@!$:g2<!%%x?=O3S?c!{B1c!vW&!{B$!s3'!{B0c!wO9!s~->O3S?!$rG$S?!+e?%?!yU%O2S?f!w[,!sL&!wT4!ss-?O3S?g!ss&!#u{%?h!w]4!sI&!{c8!#C<$3S?i!w_7!s<'!wX0!s`-AO3S?!%+z$Q?j!wZ/!s<'!sZ5B!w>'1@f5!&sh$Q!+ek$!v|&9;eS?kO1!$r3,!sA&f=Q!s?+TQ1Uf8O2S?lQ1Wf8!sI'E!sI2@!w&$f!&'i&Q8p!#<r1fqO3S?mQ:D!#<]&g02kWS?nQ?mO1S?oQ?nQ:DO1S?pO3S?qQ4_!sa%!sp%O1Q?n!s`%O1!s?$HQ!&}C'?nf1!sG$f!&}C+H!&}C'l5!&}C7?rQ?mQ?o!#sq%?oO2Q:DQ?p!s7'pO2O<fIO4Q?q!%7X2M!%7X$?s!s902O3S?tO!%7X3M!%7X&?u!s>46GO3S?vO2S?wQ8vQ?sQ?tQ?uQ?v!%6bEM!sp-!%7X-MO1O2S?x!%7XP!st/?x!%7X32O4Q?w!$wH/g02lVS?!%$x+ftO3S?zO!%7r&?nQ?zO1O2Q?!%%x0JO3S?{!sN0{!$I4$!#l\+f1Q53O1!+NU5!$E0/!&t808HO3S?|!&t,28!&w`'CQ8M!&N?%3!sf,9V!s/&!sa+!'?Z/DO!&vt4DQ5@!$FD&?}!{_$!tc2!tU5!'@N+M!s{/!tU>!u8,LQ5C!sX+!t?'!%6h;!s+6J!$q&-f6!s=&8O!s=/S?~!&uu-!s+%M!sH0@0!$qr0!$ro1;<!t53!sQ,!$r@~1!%8='!$r@76O2O3Q9l!&tG~!&tG05Y!t\,=GQ9d!tIN!%;3W!t>%!%'r'6!$LV_9d!&ph/!sral!&q\0@1!$MJe5YQ5fO3S@2!'Gn/!saH\!sa&3!%RY/!&kb+!$vF`Q!#4\4!&i@'2!#@}'f6O2S@4f3!#@n-!sM0@4!-=Q$!sC&!s@&f3!%=I,!s;&6!&h~$@5Q@!#jw+f!%q>$!+@A$!s7$6!s7%5O!#xg4!s+5!$?,7!s+$!&gj%f0f=fKfJf<Q9C!#I`+zO3fBfPfQf^!#DL$!+X|%i3Q7__sat1!#sn$Qi3R!s7&5!s7$R!s='S5cstr!#t+$Si3T!s5$!&a+$T!sr$!$uC%i3U2E!s>%U!#ti$i3V2H!t,%Vi3W3H1!sl%Wi3X2!sx&Xi3Y2q!s2%Yi3Z3H1!#x>$Zi3[3H1!$@]$[i3\3H1!$@p$\!sk']3H1!t?%]i3^2!tc&^!tc$hi3_2H9!s8$_i3`2H8!s2$`i3a2H!&cP$a!ti'b2H!uk%!#{q$N!s+$g!s8$!$B9AO4!#@W$3Ef0O1Q?0g02m9Q?6Q?9f0O3i3c2N!#Ra$c!#{`'!$?3:1qQ>yQ1DQ>x!#qF5!yi$!yJ%!#E4-1jO3S@7!yl'Q@!#qi%@6O!#d%%g02mSp+025!#xL%!s'$!%XT$!#xL'4!#xL/5p!'sy%@!&/f&!$ym$@9O!#xO,0O1O1S@:O3fVfUf!~1$!&/M%!&,i%!%Wg$fX!&#e$@;!tB%2S@<!tB%!%>M$7!s=&!&&7'7Q@;!&,q61E!%@:$!sL%8Q1ZfY!}x$\Q;!#r]$@=O2S@>!#E4%WQ!%Yt$@<Q!%YU'1Zp!&d$$!#l;0e!se%?O2S@@!%Yw/@=f!%YX11q!xO%Q!%DL6fYO3S@A!#vr/nO3S@B!%D+$1[Q?W!tL/!%<\$O2Q1[Q7Z!tf3f!tf%C!sJ&<UO3f!#_M'HQ@AQ@BO3S@DO1!%[@%!%D-$!ti'f0!%GR&OQ8!-%O%7^Q?!&fG$@E!%Z{03k!sh%O2!uI0ZO3S@F!uI0oO3S@GO2S@Hg02o>!t?&@H!%[O/HQ2J!#E?/0O3S@IO3!-pl&!u@-FQ@GO3S@JO!%[c'yQ2JQ@IO2S@K!%[H0oY!sW&2f0O4!$G{%!,Vh%DQ@D!|N,!#Zk&7Z!|1%7[Q?!-<='DQ@J!sQ-!#ZG%7!,VU&[Q!+-@%S@LQ?!-E&'!xb%@KQ!v]+!#{<%HQ2a!ue01O3S@MO3!t2-]!}x422O3S@!&f=+@N!#Pm%]!t?$3eQ1!+20/23O3S@!-9`$!z?,f0!sJ04O3S@P!z1+2i!z10!,yr&@QQ1!%M]0!s^$R!zD3l!sT%SO2S@TO2S@U!yN/KQ!%bR3!z8%!sM1iQ<_Q<`f0Q@QQ@T!#QN,gQ@P!#fx'?nQ2gO1S@VQ?nQ@PO1S@WO3S@X!#Q<??r!sn$V!#N8%@VO2Q@PQ@W!s7'WO2O<f2O4Q@X!#PP2!-\[$S@Y!s90!w^$Z!#PP4;!#PP&@[!s>46!{&$\O2S@]Q8vQ@YQ@ZQ@[Q@\!#OZE;!sp-!#PP-;!#6|$^!#PPP!st/@^!'P|3`O4Q@]!#PP%<O!%a#0!,{9$@_!#P8-fbO3S@`!#P5-@`!#P]68O3S@a!sN0!&[8%!&\O09O3S@bQ2Pf~!'R+=:!#Y5%!#[#'!$t413:Q2PfS!sh:fhO3S@c!sh2!$tj&!,jW+!s^%!s;'!%P'7Q!#aG&@dO2S@e!#C%-!#d/+PO!#d/8Q!#d/7!sz'O2Q@d!#cr6!sG%!%Er'@eQ1WQ@!%RW&!$ty/R!tn+feQ@f!#iN/l!#a233K!t]0!,|h%!#`z$!s3&S@g!ta1!s>$!%GN1@gO2!tb$g!tb1!,}/%S@heQ@hQ96!'W_$!tQ/8z!tQ0!'WY%O2Q8{!tF1!s@$!tF+8|Q1WQ8{!uz2!yI-F!$uo&@ieQ@i!'Q?'=!'Pb/@jQ9If>!'PV$@k!,#W6!%e;1!'Ld':O3!#Wq+<nO!'oJ+!#Vr0!'O3-!t_%l!$vl%!s?$@l!%f'%!t27@!t2+!s:+9VO3Q5?!t=+!#VrLM!'MG2!s2+!&<52!$RUO8QQ>g!#QFD!#PfV!#PX%]!#PXHg!#PJ1!$yLfR!#StJ!,+2+!%hrc]!'qx-!%hY$O!,'$k<Q!#QE+!#31$!$:7$!s7$!|@'m!%[V&W!,=>&@nQ65!}i&1[f4Q<VO2!#Qx$!'<f%!%i&9!#QwI!%i<']!$Kd$CQ<IfO!#4j+vO3fNfHp!,~o%2;O9!ut$!$Kw$!%Gd$bpB!%i@;frO3S@o!#A8/!%8Y&<x!%h{+!#Ov%p!#Op'!%IFeS!s+$!#S//!s+$U!tx,@QQ@T!tT$O!%ia=e!w2$!#C523O3S@pQ?!%k\&!%gb$<yQ@OQ@OO2Q<{Q@O!$L7$df1O6i3d2P!#|j$d!#Qo%!$KP01!$KP2!#Qm%!sD'!$NO/!#Ln5!$$g'Q?3Q1[Q?7Q<;O2O4S@q!$+$6Q?4Q!$DE$@?!sM%r!%jG3!s`%!s4+r!%jG8@;Q@@!%jG-5p+01\!%jG0@<!%jG11E!#Qd'!&-U$6!#Pm%9p+027!#QL,9Q1ZfZQ;p!#G3$s!#QV1@s!#M]-1>Q@>O2!#PO$!s}$!$n$-Q7r!#T:%5p!+HR%27O3Q@;O2Q!$mb/7!sK,Q@;O5O6i3e3Hk!$'&$ei3f2!s2&fg030:!sU/9Q@:fVfUp+01RfT!#Cp%1!#Cp11!#Bx&7XQ2Pfq!#A~1!$H~%S@tO2S@u!#Ba8?X!'nQ,?Y!#BD2B!#BD6B!#BD9!-7]&!#^S0f3!#==%v!+-sJ!'eG'!%{^+:O3S@w!#=O+!+,uB!+,&D!++UD!'YvD!'WjD!++a,!+#^b!s+$!%[b$uS@x!+#N;1EQ!,tP$[f4Q;IO2O3Q@nQ?lQ!'~Mg@y!%lY&1k!%lY$@p!xn&EO!%[+&!|F$3O2S@z!sO%!zo%9!sG1;O2f7fafhfxf|p+01c!%lb/!#73$!#7K?!%lh7!#^J'!s'$4O2S@{!tO&!,uI$@|!%m1+@}!%m17@!'C#%@~!%m1$A0!s?,4YO2SA1!%m1E@~QA1!$r/b@9!t\$!#Ri$9!%m1;!#Rv$>|Q1DQ>{!#bd5VO3SA!%?<$!#bd/kO3SA!#?3'QA!#K4%A!#Vf$A4O2SA5!#SQ$!#;?'?nQ>zO1SA6Q?nQ7WO1SA7O3SA8O1SA9Q1DQA8Q!sb%:O2SA;Q8vQ>|QA5QA9QA:g031gQ>{QA8!#UrB>zQA6!uv&A6O2Q7WQA!%I4&A7O2O<SA<O3Q4^!sw$4!tI%QA<Q4`QA4O1O6O6f0O4QA;!#V=22!#V=$A=!s902O3SA>!#V=42!#V=&A?!s>46GO3SA@O2SAAQ8vQA=QA>QA?QA@!#UGE2!sp-!#V=-!zo%AB!#V=P!st/AB!#V=3WO4QAA!#9K%3!#9K13!#Um&@A!#U]/A!s>+G!s>0G!#9{'^Q2Pfu!#Ue=1!#Ue>!%td-!#Vk,f`O3SAC!&JP%!#U~8aO3SAD!t%2!#:`&H!#:`6H!#:`0?bO2SAE!#5h-!#Ul+I!#Ul9J!#Ul7J!#Ul+?b!#Ul6J!#Ul0AEQ1WQ?b!#Rp1!sQ$!$8s&SAFeQAFQ96Q3!tZ332!tS0!-]q%O2Q35!#UW12!#UW435O2SAGQ1WQ35!tP1!-\8%SAHeQAHQ96!$8?+!tI'?d!tI0?!#X$'?e!$8y1d!tI+?f!t-&!$7q&AIeQAI!#U=$@jQ9FQ@k!+#2-B!#UN-Q9IfC!$-J&!'~xR!$+K,!$,h&!'~]'!'~R'!'~G'!$+o'5:Q!'~-:!'}k'!'}U'!'}G'!sn+!'}P+PO3SAJ!s=&?|Q!'|_8AK!t|&AK!%N;/AL!#Uz7=@f2Q!'{m5!%xR$!s1$9\!%x]-!'{^,!'{T$!s1%^!sJ1!$,:~!$,:%!%xTA!-nr$3Q!'z`~!'z`M40Q45!ta'!'zLMQ!'y+D!#E=D!'wBD!'vmf!'z/,!'ox1AMO!%zp~!%zp5!&&HNvQ9wQ!'my'3Q1[!'ne$43Q=MO!$a7$1TQ1[f9f;!$'M&!sR$>!$W{%WQ!/Gf%9yQ!'lU~!'lUMAN!%}h$;zQ99Q<v!#6y%!#9\&Y!#:2&!#N:'!s8/!sU'!$f2'YO1O1!s=$!sR,6p!&Y`&G!%n]$?!%}N5M!sP1OO2f9f?fJfufw!#I'&Ep!'j,&!sJ$!s^$R!%}E-3!'iw,!%}E%!#[@0!#I,1Jp!%t>$!tR&!&[5$!%}E1!#[7v6i3g!'ie$!$,G$!$+u$!#[M5i3h3PG!$-2$hO4QA0!%~$&@:O2SAO!%~$+!$&G$AP!%~$:!#Ko%fWO2SAQ!w}%@!-NA%@}QAQ!#@a$!'hT02MfNO1QA2O2SAR!s;$!#aR&0!si11[Q@|Q3zO2f0!sp+!-L}-!$+b'1kO2SASQ!#y51c!#:3$TO2!t5/!tS&OO1Q?1O2SA!+@y%AV!'$j-!#F:%W!#Jy+W!%I<$AU!tZ8Mf|O1QA3O2SAX!t=,!s{$Q!-NK2p+0!-4F$SAYO2!t@1Z!t@,Z!t@6!#M=$A5!t-2!tR&}O1!$|h$!s~5[!s~,[!s~/f0Q?0g032PSA\!{j$!#^Y%!v}%!si$5O2SA]!#H2-SA^!$ml5!&'m%O1SA_Q?3fPp+01TfZfLf0O:!wH,A^QA_O2Q3cfP!|/$1TQ3aQA!/</%q!|c38!y~$!uH+!/%N$A`!tP63!$o>'!t+$Q!t+'!v=%QO1Q7\O2QA`!t63MfRO1Q?XO2SA!$Yn$!vw/p+01AO1!$'%%!x71gO!#d2$!vI'!tj$b!w4,b!w4&a!w4&!uR2!#`~&!sf1c!uR64!uR1!&+#$!&os$!sq%:p!,%c%Ad!z@$!t7&!{:+7!t&%e!t&66!x$,f!t,%TO!#F8&P!z{%!t2-0O2Q?<O2SAgf^O6!uI,Ag!t9&6!t9%h!t965!u=1S!u=4;!v5$!}k%!$uS$<!#}}/2O3SAi!uO/8!sj$!$~r+V!u@%j!&qv'^!u7,!t+$1!x55i!x5%SAkf_O6SA!'c]&;Q@M!uQ$k!vd/QAfO4SAm!u/0<!tl%2SAn!wF/!tx%?!,0++!/$A$Ao!v;68!wN,p!v>%V!wN-!$yr,DO1Q@NO2SAqf{!wI/1[QAq!uS3j!zb0!/+8$ArQAj!t2%U!wJ-@z!w>,>Q@P!u7+@!,[L'!%5j$!u4,>u!$y@$!tt5EO1Q@pO2SAsf|O6SAt!t$&=Q@O!t|'s!v:4QApO4SAu!v|0>p!,4J%1!&]@%Q7d!#6X7!%II$Av!$ZL'Pfb!ta,FO1Q@RO2SAwf}O6SA!#B[%Q>t!t\$w!u_$O3SAy!%S/2!-Qw%ACO2SAz!#3'7!%$^-p!$@8$O2QAvO2SA!#`V&!$/|$A|O2SA}!#3+&!#;/$SA~QAzO2SB0O2SB1Q1qQ!sJ/4YO2SB2!sJ&3O2SB4Q8vQA}QB0!s+$3g034:SB5QA}QA}Q3kp-0QA}O2O3!#`~@A~QB2!#`~bA|!uA$!#]u$|!#`~0AzQAz!sB'zO2O<O6SB6Q8pQ1TQA~!-,n%!#68$B2!s5+SB7!u0D!ya&{!sC/!w4,!sk$8!sB/4YO1SB9O!uggB8!uK&B8O!$yr&!s=$O3eQ3zQB9!uv%!-0L2!$7}%B7!$4z,@_!$3s27O3SB:Q2Pf|!#]4=8!$3sB1Q2PfQ!sh%AG!#\V2M!#\V6MO1!#p87!$4'&!#p80Q!#p1=!#p44!-L:+>!&lf&B;!#ov1SB<!$,18J!$\I1=?!+Si-SB=!$\I4N!#UiE!$UIE!s+5]Q5kO3SB>!s7'!&kk-h!#Xm%8UO3SB?Q5wO3SB@Q5ZQ=F!$Xbf=FQ5ZQ!+rA'!sr`!'lP%!+M''BA!#SY+!$/n8!'j499O6SBB!t;A!u{%!+tJ+7!#sci!#TU$u!#T-<!#;m,1[f2f3O2SBCQ8_!$Wy$SBDQ4Y!$X>'f7Q5~O2!%p[$f:!se,68f8O2SBE!%[p'3f4O2SBFO!$Xe:!#SnNu!#DV/MfaO1Q3@O2!#9j7PO1Q?d!#@`326O2O2SBG!#<J'!/3x$BH!#>3$a!#S/'D!$-~$6Q?d!sy-3@!tH&f8fGfsO!-3v-!#u4GpB2135O4QB!$-g$2!#QD$!sn%f!s21!&#0+!#Hz&RO1Q7UO2QAc!#@&'!#FV'3tQAe!#Eu,!#E^+3|QAhO2QAlQ!#B|'!#Bm-2MfVO!-hS&V!%2N%Ao!#BA,!#B//2MfU!sU+U!sU'rO2QAtQAuQAxQ!#>f$B1QB4QB6!#7r%;!#nW1;!#6J$!#8%06O3SBIQ2Pf{!#8%1B:!#7t?!#mS'dO3SBJQ2PfP!sh23!#7J0!#89+L!#896L!#899N!#89V!#7]:!s+$B=!$=h18O!#7HoYQ9!v3$KQ5ZQB?!#5of!$f_$9d!srJ!#66D!u>F8!$h'%BL!u>1BB!#6%~!#6%4f0f6O2QBD!#R-&f!#42$f7!#5l&!|7&B!%<7%BE!00\$!#5Yp!#5E-OO1Q?c!#5E45!#LR/C!{8%!#7C$Q2Mf`O1Q@c!sH%!~+$`O1!#5X'C!#5X$5Q?c!t4-@c!s_&f:fPfr!#5XT!#5RP!%au8!sL$Qp!$[o+?2Q!%Wb$?8!#Kd2QO1Q?WO2SBM!#8x7@O1!$\?$@C!#YC1B!$Zf+B!+A}$QBM!#WW%!$\Z'2QQ7^!sN+7^!t2%2O!vs$7_Q!$\7$1HQ1!%C\:f0!%CP%<!%CP,UO2SBO!$Z3&fPQ@Mf!'$S%!%DJ9@M!%Wi/3s!'IL%!sT9Ai!tC1!sL'!t,+f0!tX&VO2SBP!tX&Q!s='p!/%z$SBQ!vb%!th0BQQBOO!%FG0!s['EO2SBR!t7/!/;5&XO2SBS!$_G-!x/%YO1QA!t:$T!x/8HO1QBI!{b41n!{b0!$XS$BU!xA,!/4~$QBT!#7q+f!-'W/BRQBP!u=1?C!t{&!yg$VO3Q!,dd$!sC$2F!ue,;!w1$F!,dd%1H!,dd1N0!#MH$r!v7,GO2QBS!,d_&!s:&fX!tN%!s5%HfY!$b~&!s7%IfZ!&>W$2Ff[!tN$!vY1\O1QBJO2SBW!vY4!|F$@b!#3:41!vV0?!vV%!%bX+BX!vV&WO!#eX&NQ7_!t`&JQ!/@X5p!/=}&LO!%Kd0D!/`v,1O1Q!/`i&TQ!/`@'2O1O1SBYO!$jH&!/Lu$3O!/N}'BZ!sW$c!0R`$!sr$4!#5-+!v025!#Dc%SB[!v055!#Dc&!#DN4\!uv,\!uv&!&,2'2ji3i3NK!'oo$i!s9$!%P%$!%O{%i3j3r!,s$$3j!v<8!wj$]QB]!v?2Cf!#FB%!{Q%K!x>&!#uW&!$+l'!#rw'!/L,'!vJ,p!#R&&!/Su%!%Ym&NO!#]',NO1Q3:!vP+!$5Q&C!/:402!07>$!vs2p!#GC'O2SB!#5X%BH!vP,H!vP&^!vP$+01h!sx,D!&l84?!zP3!%h,$B_O2SB`!&lM2J!&dl$[Q7}!s^38!s^%a!vO$!#_J$KQ!,Q-/!&lb,!$4e$27Q8AO1!&lg9Jp+02M!&h-/Mf!&lgB!,W7&f!&gf+Nf!&lgGLp+02O!s`&;!+4a'!wE6!/;{-fpO3O2SBb!#6+7WO1Q8zO2Q:B!uq+K!{J%c!wx,c!wx&b!{J'!&6wCBd!w\0IQB`!w]&{QB_O2O3SBe!wK&!$sN0@O!%_Q,J!xr&@Q!w}$!tp'FO!#e3/!#gA'E!#jV'4SBf!&m58BQ:7!#{W$!,]^&!x,-L!wP/SBg!&m58CQ:;!si%!xp0!+b>%!si1h!&l{7:!ua$!xy0!&gS$!xy/MSBi!&:N/!&l_9!/;6$Bj!&l_IQf!&l_1!06p%!sE'!tU'!&l_4QQ<!%e:,Q!'?c$!&lH'!wU5L!wU,!zc6Z!zc/s!zc%k!zc8ZO1Q<ZO2Q:!04v%!#v^$Bl!z`,l!z`&!&&&&!&=88Bm!vb5;k!&lQDBj!&lQ/!'eY$Bn!vR+P!xg'!te$o!vU2PQ!+c3/!y[&FQ!#4M1!'@~%O2SBp!&lA$!vp+;nO2O1SBq!&lQ4!v@%YO1Q@oO2SBr!v`$SBs!vc3YO1Q<vO2!'Fx$Bt!&lc$BuO2SBv!ve'u!#k%$BwQBrO2SBxO2SBy!t?&!sz%Bt!&YH$B!sO$!+Te&B!+Te%B|!s`&!+Te%BvQBxQB{QB!+TeABsQB!+Ri&BsO2SB~QBu!s~$!#hL`BtQBt!t#'tO2SC0!&k5-C1!&4aBBwQB!+Sjc!uA%C1!#l[-BrQBr!th'rO2SC2O<O6!%NT5rO3SC3Q<zO!$|9,C3O1SC4Q?nQ<zO1SC5O3SC6!$MEBC3QC4!tD&C4O2Q<zQC5!s7'5O2O<fGO4SC7QC6!$xr/sO3SC8O1SC!'@V$U!tT$!#v$$C:!$xx2IO3SC;O1SC<!sT-!#r7$C=Q!'lV&!#>l$3SC>Q!'l,5!~}'xO3Q2PfdO3SC?!$I[8y!#lM1SC@!#Zp+!'\i&SCA!sa'!s>'!#Zs7!'[w'CBO2SCC!#TS-SCD!$Is+!'mA'CE!$Iv2bO!$Iv6!t$'O2QC!,H,,SCF!$Iy+!sJ%!&lj$CGQ1DQCCQ1WQC!,H2&SCH!$J#/!+Xk'CIeSCJQCI!$xp/}!$v2&CK!%c@5~O3SCL!ty0C!'_+'2U!s3'SCM!t}/NQ9:!sA%!tv&O!$JU+CMO2!t~$M!t~+P!$JU&!%[5%CQeSCRQCQQ96Q!'A^&CS!%\n8VO3SCT!tp1T!tp/!s3%SCU!tp/V!tp$T!tp,W!tp-U!tp&!%Y_&SCX!tp&!+~i%SCYeSCZQCY!$KB+IQ!$yA7!s%+!$Je2!$IZ&!$IL-!$Il%K!#r1%!$JO:U!sj3!,HY'!$K?'@wQ9X!$JA5!%Sx;9OO3SC[!sw3!$d|+L!%SF7!tc,!$Ls&!sj5!,I}/!$zq&8K!tl/!$zv7SC\!#tnK!,HU-8Q8O!'Ez6M!sL0!'Em0=A!si2!$L>/SC]!%RS~1@Q5]!%Pu,D!%R@0SC^!$L&~1!%Sy0=G!,l&&FO2SC_!tW0!/%RC!$~0W3!$~0T!'Wr,Ca!#hl_C_!%R50Cb!#xTf!'|w'Cc!suC!%SN,!t?;p!#j0_!#iz$!#|j5Y!+@W$5tO3SCd!&zG$Ce!wMI!sh$Ce!&LE'!#z%3!$nnk!$O`%Q!#6W:!%Su'3!#8S'f8O2SCf!%T#-SCg!sP2Cff!'VV,SCh!#FH%@m!0f4$TQ62f3!#8N$i!s_&8!%TQ$CjQ!'kP&f9!s9&k!%jh+9O2Q1Wf9!&X+&C!'50,1[f7!tm%m!#9A%n!#H['f7!-hw&!%$>':!#Il%Co!#H#$Cp!#LE'Cp!#ke$CmO!#{y:!s+;!$Q%Of0!%om2\O3SC!0G8%99!/XR&Q4qQ2UQ!s?&p+02TQCq!sD$Mp!-WZ$f6f9f[fkp!-o\&Z!#Op$?SC!,pW$!%'a6!#L?4jO!-Po0DO!v9$s!vo&tQ!#LL1jO1Q<tO!#cD3P!v{'u!v{&v!v{,v!v{&sO2!$PE~!$P%-UO4QBy!&S19J!#[,$!-\%$!&S1HG!w<$fmflfkfgff!&~p8D!&~p-B`QBdQBeQBfQBgQBhQ!#Vd+2Q!#S$:2!&~pABj!sd$nO3Q!#R^;Bp!&~p$!#Q}0!#Pd'6>O2SCwO2SCx!wi'w!#QF$Cy!#M7%!s3${!s`4GO2SC|O2SC!$=_&C!$=_%C~!s`%D0!#QF$CxQCzQC}QD0!#QFFB~QCw!ss$!#Q;fC0!'#--D!#Q0CCyQC~!tIc!u6%D!#Q05!#P}%!#OO$C9QC:QC<QC=Q!#NJ4C?QC@QCAQCDQCEQCFQCGQCHQ!#K2$CKQCNQCOQCPQ!#IK$CSQCVQCWQCXQ!#GkQ!#D@,!#BqD!#AmD!#@^D!#?CD!#>nD!#>A~!#>AUCd!'%^$D2!#>$MD2!#>$~!#>$ICgQChQCiQ!#<n$CkQ!#<H'!#<4$Co!~M%D!%#x+D3!#;l~!#;l+Q!#:`C!#:6$Cu!tq&4!tq,4!#9b~!#9b<C{!#9b~!#9b+!$&v:!&>[&3i!s2$!&>[$!&>U%f[f1f5fSfKfCfAO;p+01J!&b|X1!&b|&!$$D4BVO3QB!%b2%!s`$QQBP!&au,!#}r$V!&au1o!s+'!%ADh!#@n&AR!#A~$!#@I$AXQAT!#o;'!$MZ$D5!yK,5!$]m%R!yK$QASftO6Q@8fYO6!#gt%5fVO2fFO6QAOQAP!%'F$FfVfUfTO3O<O!$hy$!u9%F!%m~/0!%m~4!uk$ji3k2_!&Au$!'-p$i!&AQ,!uh%!uq2!s+$k!&i/B!xq%!sLHm!sLHn!sLHo!sLG3j!sL712R!sL$212!~Y$3!vl%!|/$!&h0%s!s+$qQ6^eQ3uQ6_Q6`Q1=g034`SD!$/-&D6O!&Nq&D6Q1GQ1!1XY&D6O4Q!1Xj-D6O4f1g0360Q!/ID+D6!#rw$g037Bp+0!/Iu'Op!'oB&Q!%qh&1P!%qh-!/F?$O!y}'1!1&L/p!#~b'3f2f1f3g038n!s\$!s6$mf0!/>qT3O!/<R&R!%J}$!/8|5R!&c~+f0!&c{,DQ2[Q1DQ7R!#N&&[Q7QQ1cQ16O1SD7O!/8u6QQ!s?$!$wT$DQ2\Q2_O2SD!11C&!s$$!wo$!/>qU4!uE+S!uE<S!#P^$!uE,S!uE1?=!uE-SQ!u=:S!u=-!u27g03:WSD9!t@$!xZ&R!xZ0S!xw%!xZ'!'ol$D:!x]/!+iS$D;O3!&`|$!/>I'!/A<$!/@d$!wK&!/@_0!u+9!s?'!u+6!w#J7!w#+V!w#%!/=65Vf!%RA&!$29$?!/8R'2l!ts'U!s<$!u%,?>!u%&!/=/2!s?'!yF+mQ!0uR&!u/&!w&%W!w&&V!w&0Wp+01UO2SD<!w,&S!w,%=!w,/R!|d&8f7!/=0279!/<`7Y!1M8$[Q!/<`2:O3SD!uf,s!uf,D!uf0D!uf'!/<f2D!uf3tQ!0su&!wo1!tY'Z!-I4$!$4t'!tY+;O3SD!/:L'2z!tY-?!tY0?!tY&!/<s2!s?'!tY+{Q!0rV&!w?-[!w?&Z!w?0[!vD$!{C+W!#4w2!$Py$3!&cm$!&s4'!/?-'7O1Q!/>y+36!u2,!uU+>O3SD!/<^/D@!t~%!/<^3!s?'!u?'37Q38!vp13<!t1,7!v=07!u|&!/<a4!v=23=Q!0o]&!v;+_!v;&^!v;0_p+01]O2SD!-L:%!-@w$SD!/<_/Z!vA&@f?!vA'!$;G$;O!$7x$!v36BO3SDC!v30C!u5&!/<d2!s?'!u5+CQ!0nY&!sP%!/=_-7!sl'!/<g3!sl3HQ!0m3&!uy&c!uy&b!uy0cp+01a!y6+_!y63^!us&DfC!/?T,7F!uQ/!ul+FO3SDD!tp&O!u^3D!tp2NQ!0kn&!uV-G!sd&!#863G!sd2SQ!0jX$!uT&g!uT&f!uT0gp!&,b$!uT&c!uT3b!uT&HfG!/?8,7H!}?&RQ2S!1L:%!t\1!uh+JO3!tf2WQ!0ih$g03<?SDE!%1t%fEf9O!$#o&3c!0i+$!0i_$3g03=Yp!/=f'!u5,!s6$i!u5+g!z[%F!u6,f!#:6$GfLfK!$[$$!#\J$!zK%!s[,!$[$11b!#~Y$g!$l$<1cO3SD!&s2$!$[5;MfvO!$ZT1!0n]$!#~\1fxO!$ZN7!+EA$@xQ!%Wf,`!-W531hO3SDIQ2MfyO!%5Q&!$@R$!$@Y$`!ua&n!sD020O2f6fVf]fmfqp+01X!+ETa!w^+l!wn$!w^+h!w^%J!%Wg+DK!%Wg7DF!#`%$DL!%Wg$DM!s?,4YO2SDN!%WgEDLQDN!#]xbDF!t\$kQ1@QDFO!%Wg@1!#dC%1g!%TH$DO!s902O3SD!xs$!%TH/!zI$43O3SDQ!s>46GO3SDRO2SDSQ8vQDOQDPQDQQDR!%SRD1g!sp-!%TH,!|0'T!%THO!st0DT!%TH3LO4QDS!|m&h!|m2h!|m'!|:$fh!|`>d!%SpN!{R&!|i0y!|i7{!sM&SDUO2SDV!|o096Q2Mfz!sp'!$0;,!s^$!$080!sq+O2QD!$+D,!$02$!sD&!%Qc'DVQ1WQD!&^s+!$0%%f|!t_+WeQDWQ96!'5@'!tN+7Y!tJ0!%j3%O2Q@t!tF1!s@$!&'4+uQ1WQ@t!tB1!/@Z&DXeQDX!+Iho!%OG,!+GhD!+FID!+E#,!%I5~!%I58Q!%F=&!yT$p!$Z<$Q99QB!+D@%?_Q?`Q2U!s7+!$R0'HO1O1!s=$M!s5&!#6f%!$mE%2!st$!%F%5<!sP1>!+DQ'dfffgfkfsfwp!0yj&fp+02A!+DBUAc!%E`2!+D#tDM!%D}&DGO2SDY!%D}'!#<s&Z!%D}%!%An&FO!#Iz,LO3O2SD[!sE$!#]o%f0Q1cQ9kO1SD\O2QDJO!#]\'J!$IP41!''=%O1SD]O2SD!20M%!xL$P!%FH8!tX%!%1s-fM!tX%_Q!tB0DKQD_!st+!/Tg$!#P|,LO!'?\0aO3O3SD`!$e4&I!t',SD!$eAH1m!$eA,HO2SDbO!$eA&C!t;0bO3SD!/E]+!#Rw8Dc!s}&l!s}-!wp$d!$e[?!t7/c!#SZ'm!$ehBIO2SDeO!$eh1ftO2SDffp!ty1DfQD!':/&!$\d-fuO2SDg!t-/!s@'KO2SDh!&+9,!#Rl0DgQDe!sx7vO2!s0&JO2SDi!$dLGfx!$dI@fwO2QDh!$dF+fwfK!tL%2FfxfL!$d@+fyfM!$d='NQ2F!u7$012N!$\M-1!&F}/!yg%2O2SDjO2SDk!$\M24!$TZ$!$O3&4p!#B\%!sj2b!sj%lO!$\Y+5Q7W!s_,5!$\Y,!$`1%7QAO!$\Y;!&#-&f!$WR+7!$V%,g!wc%!$Z&7!u603QDk!u7/3p!#IM%Dj!tz-4Q>w!u[-!vH&jQ!uG$!u,'0O!$UL7!+Ts$!$UL&!$Yx51lQAY!+NA%p!$}y$!uL-6!uL0!x'%Q!$gl2!|F1?4!$n{%7!#`n,!uj-8p!#9W%1!#\m'7Z!#VF$TQ@LQBYO2QBZQ2tQ!1Kp-6O!%$c&!%I0%SDm!-EE1DnQ!$h:$7O!$h:&7!%A2%O2!{x58O2SD!1#G&!tP%9si3l3Hrb!w~$l!s+$Gi3m3RBC!s3$mi3n4RBA!'FU$ni3o3RB0!s3$oi3p2NK!s2$p!s+$!-6^$!s8%Li3q2rapB013q!v\>>}!/`k5!#fL%!vc-!{=$m!vc+RO1Q7Y!vc'7[Q3{O!$kY0TO!$h2+!16B&!%G'$1!#Qq'!%,?%P!#Qk'TQ4?!15:2!0Hp-!%DM%@p!w#9YO2SDpQDpO3fN!tY,Z!tY&g03?GQ9sf6!#M2&qi3r3HeqpB213r!vJ$!,d,$!&5^$m!s+$n!s+$!#sR$p!s+$!'3\$!'3V%f}f4fyfufmfefa!'2v%8O?!sD$!#w+31p+01XfWfVfUO9fz!'Z,a!#8c4Di!&<d/012QQDe!#v/2Di!#v/03l!s+'013EQ2WQD`O1SDreQDrQA\!}n%DcQDJQD]QDafGp+01IfOfC!%Vw,D^Q3cfG!x#'!#>2,!|W$!0?y$!#>%$O!$qC,7I!%Ph,J!%Qo+H!xp+^Q7IO!$qu3!/l\/O!#?4$s!#?4$!#S#'np!/c@%!{%%j!xg%!10d&[QD!-3|$QDsO!%V;-Dt!#515i!#51'!tm$!-|f%!%L03J!te/P!te%u!te2o!|^&SDv!th&!+f}$DwO2SD!$5W&D!$5W%DyQDuO2SD!s3${Q1qQ!sJ/!#T_$|!sJ&}O2SD~Q8vQDxQDz!s+$}QB5!s/$x!%Ku%D!1[y$!#U4@yQD!$5QcDw!u<$!#U4$w!#U40DuQDu!sB'u!%Ku%E0!%Ku%DyQ3cfJ!xr'D|!s5+SE1!u0D!wT%Dv!sC/!w/,!sk$2Q!%KefDwQE2!u;&E!#4E&@!s=%!%Ke4J!%Ke$JO!0zZ,!/Kf$<f0O4QE1!#U4%lO!#U40!,oY$!#^{1gO3SE3Q2Pfl!#UD1DI!#U7<!#U'$!#Si&!sZ'!s8$!#U'4}O!#^n<!&<\HKQB;O!/C/BL!-w-78O!+tB-!'$>/3!'$>O!$5UDB>!%JZ$E4Q5ZQ9b!%:uf9bQ8T!$P8+!srC!/DHed!-nf+SE5!$9GB8[!sxA!v&%!$8\5!&?Hd!#XE9TQ1[QBC!%J?$5!|['f6f!yI$aQ8`!%JD-8a!%J:'4f5O2SE6O!$8Q@!&?lIf!%J:0RO1Q?7O2!#7j$A^O!%gD&Q2Mf~!#Va'3O1QA]Q?7!sZ&f7f<fBfbO!0VFGpB!%IH/D!$7a$!%I&+3`QDt!#9f$D{QD~QE0!#31%k!#311k!#316f!#k-$k!#3-1E3!#3-Bz!#3-3z!#3-6|!#3-S!%FC??~!&],=!sI%@0!~cn!%FL%>!~Ug!$Yr%\!+08%D!&XX$!%F_N!}qE!tOF8!tO+\!tO'!uV,8[!%Fdk!~&?f0!}|$BC!#BN&f2!v-$f6O2Q@n!#Ap+BF!|k%66O2f9O2!}th@|!%Eu-Q!%z,%O2Q7\!#:y'!}p$2O1Q@{Q?1!sN&f7f=faO:!}nM!}h3!%E@@213!+>t,D[!#^@%!'jO%DLQD[O2O2eQDYQDZ!$>+&1kfLO2f>O6fwfLfKfJO3O:i3s3LR!$Dp$spB013ki3t3Sb!'W:$t!$=SBi3u3Sb!s3$3u!$;rBi3v2Kb!sR$v!sREw2C!sR%w!$<rG!$>ZCi3x2r!sx%x!$=FBO7i3y2H!sT%yi3z2gh!s2$!#hd$iQ6_!&|,$!#VY=f1Q2K!$<t&!-Qk$lg03?fQ6jQ6j!#}~%Q!#}~/Rp+01P!#K6'NO!#}~1!1Gk%f3!0~0%3ASg03BeQ6j!$bi$Q!#}?+2f0!#}?-!sn$Mf2!#}?%D9Q6i!tA$QD:QD;f4f3!#8`%!,Y[1!&tf&!#8`0J!#8`$O!#s-=KO3SE7!#8pB^!#8p3!-'a6f`O!#|hKH!#|h4PO3SE8Q!%`8%!w2%Z!w2&!sY%!ua%V!sD1XO2f6f>fEfUfYp+01@!#|hjT!wA$!xW+!-jJ$E9!#|h+E:!#|h8!1To$SE;!#|h$E<!s?,4YO2SE=!#|hEE;QE=!#L%c:!t\$!#N>$:!#|hJ!,/T$SE>!s902O3SE?O!#|h3O!#|h&E@!s>46GO3SEAO2SEBQ8vQE>QE?QE@QEA!#{rEO!sp-!#|h-!$A+$EC!#|hP!st/EC!#|h/fsO4QEB!|j&P!|j2P!|j'!|7$!%a\3!{&/L!#|ePa!|f4!-]t6f!%++'EDO2SE!&Pu5f!,G~6f!,G{4f!,Gx,ED!#|e3!,Gu1EEQ1WQE!&Rw&!#|e+!,Gr'EFeQEF!'ac11TO!'#W2!sD/UO3SEG!tg0E!/o^&Q2U!s3'SEH!tn1!s>$!&Q61EHO2!tr$H!tr2!t>-VO3SE!#S3$SEJeQEJ!#}Mz!#Fc4!s+%9^!/KE=!&N:/!,GQ,9_f6Q9\!&Ma~!&Ma79e!&MI~!&MIN7sO2SEK!&MG;!$$e~!$$eJVO!,Ff21^O3SE!%5i$!}'&!,Fc0!s50!sO'!#dm$!,F]$EL!sL+6p+01h!s|%2!t>$!$%/4!,R8$!sP,f!$%/'LfNfOfSf[f_fgp!$VE&i!$%+U7B!$%+~!$%+$E<!$%+';O2SEM!$%++!$R1$EN!&G'72uQE9O2SEOQ1TQE:Q!2BT&!$#G0f4!#|n/IO3O3SEP!#xy/!/%m21!&YI$EQO2SE!,Co21U!#xy/!x~%KO!#xy3!-v[$ES!#v}+1!-{?/1LO!%R/+1!,DE,1!&?D$!#ht4Q!$&{'ET!#yE8!t[%!,Da/1X!#yEU1TQER!u[/T!vE$O2QEQ!uF-!-ym/1!+4z-1!-1F%1KQ!ux$!uQ'Q!uQ175!uE%U!#yI:M!vt3EO2!xP$!tb'!,Bd/1W!#y[21!$&\0MO3SEV!s6$!$+jCXO1O6QDo!#ws%{3Hr!%`H${i3|3ri!$eQ$|!sp=QEV!sq&W!#w$,!#V2$!$+[HN!$+['X!$+[B!{p$W!$+[3_O2SEXf[!$+[0EX!uN%1!#vf2`O2SEY!t-/!s@'!}Q$Z!$+[;EYQEW!sx7aO!$+[&:O2SE[!$+[Hc!$+[AbO2QEZ!$+[,bf;!$+['cf<!$+[,df=!$+['>!$+[2!s:'!x2=!wU/U!wU+_!$#w71`p!#8i%1!$#w'EI!#|:&1!0X00W!#Ac&!$$40!$#`9!s`/\!+@+,!#xD&oQDd!wc'13{!s+$G!s+$m!s+$n!s+$op!$#99!{1$q!u}JT!u}+^!{>->!$#@2!$W`$U!v++?O1QEG!v+-!#B{%!$T4$3R!$#4+!'+U$1!$#4,CO!$#4-3X!vB&E!vB+E!vB2[!vB5!tu%FO2SE\QE\O3fEQ3\QD!#~b-{!s+$!#~bNef1faf]fUfMfIfEfDfCf5O?fe!#~>s!|J$!#~>1EW!#~>2E[!#~>1!uI%{f8f3f6!-9&$!$$K31Rfxf8f7f6!$x~%EQ2WQEPO1SE]eQE]!#~g%T!xv0JO3QE9!#:F5O!#:F+^f5f4fpf7f3!&W,0E9QE!#k5%4!x]$EOO!#~w-4QEU!sE%!/o3$1TQ2}Q74!sK+D!/4O+!0|Y$T!#<-0SE_O2SE`!t>'_!#~L$!$1v$O!#~P-E_QET!t:%!sA$!/4h0!}6&RQ2S!37~%2QD=O2SEa!sI&D=!#UN%b!sT&O2SEcO2SEdQ1qQ!sN/!#U]$e!sN-fO2SEgQ8vQEaQEc!s+$fQB5!s/$a!#}j%Ea!#}jDEbQEe!#V6c=!uD$!#V6$=!#V60!v$'!s,%!#TF%!u>&!#}v$h!#}v%Eb!#4o%!w~%Ee!s5+SEi!u<D!#}v%<!#}v4S!#}v&j!#}vh=QEj!#}v&j!#3x'!s=$!#}v4!uk$c!ur-!uJ'!#}v&i!#VE%T!#VE1TO!#`15OO3SEkQ!,Lt$!#qn0!+0s&!#_|;!#Tz&!sZ'!s8$!#V<4eO!#qnO!#qk9;<!#}?/!%T<35!#r&0!s=%!s8%f5!0A_%!#qxa!#zK$EK!#qxfEK!#}OO!#|XE!&HV87!/jdB!uK%!'zX3!#R4]!#qd7TQ1[Q5~!#|e$4!{J'f5!#|e$W!33+'qf8!#5d&6!sS%3O2!#qcY!#q]+!#>4%3LO2QDB!#6a$?!#3J$f!#Q}'[O1QDA!sR&f7f<fJ!'Nk/!#|FJEd!#|F-E`Q4LQEdQEgQEh!}Q&S!}Q2S!}Q7N!#j\$!'aS2Ek!}NCb!}N4b!}N7d!}NN!-2W85L!'YxJ!#Yx?\!#y//SEl!{RCEl!/,U%!zdX!z^5T!#y>$1!#y>'qQ1TQ5~QBF!$+S$!z1F!$'X06p!14'&\O2SEm!xV&Z!wN%Y!#>>$>O!#Sq+ZO1QEm!#=u%>O1!z[%>O1f7!-@J5!#xs>!z=0!#w;,!#xsC2M!&3l$!tQ$!&pR%!#k{$1TQE;!sF&O2O2eQEMQENO6f^f4f3!+gL$O:i3}3LR'!s~$}!#Ch%!,>'${i3~2!0rB$3~!s+$|Q6`e!'0w&!+{,%:!s+$;!2V3+Jp!&}/&LO!%3A&KQ25Q3yO1Q6SO3!#[T%!&B8%G!sa,Hp!2VQ&J!sa+I!#vE/!t'$!&};'1FO!#vE1!&'1$!t0%!#HT+!%9_F3o!sLHp!sLHH!#zwGI!sLHJ!sLHK!sLHL!sLHq!#|3Bi402SHpB0140i412GR!s2$1!$#:C422A!sR%2!sRE32GL!sR$3!sRE42CX!sR$4!sRE52WF!sR$5!sR?2!sR$64Hof!v4$4!0RX$!%Fk%i472Hv!s>$!|A%Mi482Hk!s8$8!s~21!w+72X!sLH0!wR21!wR/!sL+1!sLH2!sLCi492M!wf%9i4:1!uW%:!sC$Li4;1!v$%!#Oa$!+_U$Wi4<2st!s>$<i4=<CEIL_RANGE__pB214=o").
Qed.

Lemma rmrep_meta_set_avail : forall st m g v,
  rmrep st m -> meta_slot st g -> 0 <= v < 2^32 ->
  rmrep (upd_meta g (m_set_avail v) st) (write_to_mem m (wa (conc st g + 24)) (le4 (wz v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros. change 24 with (Z.of_nat 24).
  apply (rmrep_meta_store4 st m g (m_set_avail v) 24%nat v); auto; intros; reflexivity.
Qed.

Lemma rmrep_set_active : forall st m sc v,
  rmrep st m -> 0 <= sc < 48 ->
  rmrep (set_active sc v st) (write_to_mem m (wa (RCTX + 80 + 8 * sc)) (le8 (pw st v))).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m sc v MR Hsc. pose proof MR as (WF & (C1 & C2 & C3 & C4 & C5 & C6) & (G1 & G2 & G3 & G4 & G5) & AR & GR & SH).
  assert (Hconc : forall q, conc (set_active sc v st) q = conc st q) by (intros; reflexivity).
  assert (Hpw : forall q, pw (set_active sc v st) q = pw st q) by (intros [q|]; reflexivity).
  assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
  pose proof (length_le8 (pw st v)) as L8.
  unfold RCTX in *.
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - unfold rmrep_ctx.
    change (rctx_head_cells (set_active sc v st)) with (rctx_head_cells st).
    change (usages (set_active sc v st)) with (usages st).
    change (unmap_seqs (set_active sc v st)) with (unmap_seqs st).
    change (bouncess (set_active sc v st)) with (bouncess st).
    assert (E6 : ctx_tail_cells (set_active sc v st) = ctx_tail_cells st).
    { unfold ctx_tail_cells, brk_word, ctx. cbn [s_ctx set_active upd_ctx c_seq c_brk set_active_map]. destruct (c_brk (s_ctx st)); reflexivity. }
    rewrite E6, actives_set_active by lia. unfold RCTX.
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    + apply rw_cells_frame; [exact C1|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + replace (388560 + 80 + 8 * sc) with ((388560 + 80) + 8 * sc) by lia. apply u64arr_write; [exact C2| rewrite L1; lia].
    + apply u64arr_frame; [exact C3|lia|rewrite L8; lia|rewrite L8, L2; lia].
    + apply u8arr_frame; [exact C4|lia|rewrite L8; lia|rewrite L8, L3; lia].
    + apply u8arr_frame; [exact C5|lia|rewrite L8; lia|rewrite L8, L4; lia].
    + apply rw_cells_frame; [exact C6|lia|rewrite L8; lia|rewrite L8; cbn; lia].
  - unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *. split; [|split; [|split; [|split]]].
    + apply rw_cells_frame; [exact G1|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G2|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G3|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G4|lia|rewrite L8; lia|rewrite L8; cbn; lia].
    + apply rw_cells_frame; [exact G5|lia|rewrite L8; lia|rewrite L8; cbn; lia].
  - intros a ar Ha. cbn in Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|].
    destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & _).
    destruct WF as (_ & WR & _). destruct (WR _ ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rarea_rep_frame; [exact (proj1 MR)|exact Ha|lia|rewrite L8; lia| |exact (AR a ar Ha)].
    rewrite L8, Ca. pose proof (round_up_pg_ge (r_len ra)). cbn. lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & _ & Sb0 & Sb1 & _).
    destruct WF as (_ & WR & _). destruct (WR _ rb Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rgroup_rep_frame; [lia|rewrite L8; lia| |exact (GR b gh Hb)]. rewrite L8, Cb. cbn. lia.
  - intros rid r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_ext; [reflexivity|].
    destruct WF as (_ & WR & _). destruct (WR _ r' Hr') as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    apply rshadow_rep_frame; [lia|rewrite L8; lia| |exact (SH rid r' Hr' Hk')]. rewrite L8. cbn. lia.
Qed.

Lemma rshadow_rep_le : forall st st' m rid r,
  shadow_le (get_shadow st rid) (get_shadow st' rid) -> rshadow_rep st m rid r -> rshadow_rep st' m rid r.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros st st' m rid r [_ HL] [HW HB]. split; [exact HW|]. intros o v Ho Hc. apply HB; auto. Qed.

Lemma rmrep_upd_shadow : forall st m rid f,
  rmrep st m -> ticks_ok st ->
  (shadow_le (get_shadow st rid) (f (get_shadow st rid)) /\ sh_ticks (f (get_shadow st rid)) (s_tick st)) ->
  rmrep (upd_shadow rid f st) m /\ ticks_ok (upd_shadow rid f st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m rid f MR TK [HL HT]. pose proof MR as (WF & CX & GL & AR & GR & SH).
  assert (Hconc : forall q, conc (upd_shadow rid f st) q = conc st q) by (intros; reflexivity).
  assert (GS : forall rid', get_shadow (upd_shadow rid f st) rid' = if N.eqb rid' rid then f (get_shadow st rid) else get_shadow st rid').
  { intros rid'. rewrite (get_shadow_unfold (upd_shadow rid f st)). unfold upd_shadow, set_shadow. cbn [s_shadow].
    destruct (N.eqb_spec rid' rid); [subst; rewrite lookup_insert_eq; reflexivity| rewrite lookup_insert_ne by congruence; reflexivity]. }
  split.
  - split; [exact WF|]. split; [eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX]|]. split; [exact GL|].
    split; [intros a ar Ha; eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)]|].
    split; [intros b gh Hb; eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)]|].
    intros rid' r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_le; [|exact (SH rid' r' Hr' Hk')].
    rewrite GS. destruct (N.eqb_spec rid' rid); [subst; exact HL| apply shadow_le_refl].
  - destruct TK as [T1 T2]. destruct HT as [HT1 HT2]. split.
    + intros rid' sh u hl ch Hs Hu Hin. cbn [s_tick upd_shadow set_shadow] in *.
      pose proof (GS rid') as G. rewrite (get_shadow_unfold (upd_shadow rid f st)) in G. cbn [s_shadow upd_shadow set_shadow] in G. rewrite Hs in G. cbn in G.
      destruct (N.eqb_spec rid' rid); [subst sh; eapply HT1; eauto|].
      unfold get_shadow in G. destruct (s_shadow st !! rid') eqn:E; cbn in G; [subst; eapply T1; eauto| subst; rewrite lookup_empty in Hu; discriminate].
    + intros rid' sh pg t Hs Hp. cbn [s_tick upd_shadow set_shadow] in *.
      pose proof (GS rid') as G. rewrite (get_shadow_unfold (upd_shadow rid f st)) in G. cbn [s_shadow upd_shadow set_shadow] in G. rewrite Hs in G. cbn in G.
      destruct (N.eqb_spec rid' rid); [subst sh; eapply HT2; eauto|].
      unfold get_shadow in G. destruct (s_shadow st !! rid') eqn:E; cbn in G; [subst; eapply T2; eauto| subst; rewrite lookup_empty in Hp; discriminate].
Qed.

Lemma rmrep_havoc : forall st m p n, rmrep st m -> ticks_ok st -> rmrep (havoc p n st) m /\ ticks_ok (havoc p n st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m p n MR TK. unfold havoc. destruct (n <=? 0); [auto|].
  apply rmrep_upd_shadow; [exact MR|exact TK|].
  pose proof (sh_ticks_of_ticks_ok st (fst p) TK) as T0.
  set (sh := get_shadow st (fst p)) in *. destruct sh as [cells hav havp]. cbn [r_cells r_hav r_havp].
  destruct ((snd p + 4095) / 4096 <? (snd p + n) / 4096).
  - destruct (havoc_pages_le cells hav havp ((snd p + 4095) / 4096) ((snd p + n) / 4096) (s_tick st) T0) as [L1 T1].
    set (hav1 := if snd p <? (snd p + 4095) / 4096 * 4096 then havoc_units (snd p) ((snd p + 4095) / 4096 * 4096) (s_tick st) hav else hav).
    assert (S1 : shadow_le (mkShadow cells hav havp) (mkShadow cells hav1 havp) /\ sh_ticks (mkShadow cells hav1 havp) (s_tick st)).
    { subst hav1. destruct (snd p <? _); [apply havoc_units_le; exact T0| split; [apply shadow_le_refl|exact T0]]. }
    destruct S1 as [L2 T2].
    set (hav2 := if (snd p + n) / 4096 * 4096 <? snd p + n then havoc_units ((snd p + n) / 4096 * 4096) (snd p + n) (s_tick st) hav1 else hav1).
    assert (S2 : shadow_le (mkShadow cells hav1 havp) (mkShadow cells hav2 havp) /\ sh_ticks (mkShadow cells hav2 havp) (s_tick st)).
    { subst hav2. destruct (_ <? snd p + n); [apply havoc_units_le; exact T2| split; [apply shadow_le_refl|exact T2]]. }
    destruct S2 as [L3 T3].
    destruct (havoc_pages_le cells hav2 havp ((snd p + 4095) / 4096) ((snd p + n) / 4096) (s_tick st) T3) as [L4 T4].
    split; [|exact T4]. eapply shadow_le_trans; [exact L2|]. eapply shadow_le_trans; [exact L3|exact L4].
  - apply havoc_units_le. exact T0.
Qed.

Lemma rmrep_hdr_havoc : forall st m b, rmrep st m -> ticks_ok st -> rmrep (hdr_havoc b st) m /\ ticks_ok (hdr_havoc b st).
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m b MR TK. unfold hdr_havoc.
  apply rmrep_upd_shadow; [exact MR|exact TK|].
  pose proof (sh_ticks_of_ticks_ok st (fst b) TK) as T0.
  set (sh := get_shadow st (fst b)) in *. destruct sh as [cells hav havp]. cbn [r_cells r_hav r_havp].
  apply hav_unit_step. exact T0.
Qed.

Lemma rmrep_transport_high : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> W_high W -> rmrep st m'.
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#'cCp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001N!s4/W\g00XnS10g00YQS11g00:IS12Q!s%1g00:nS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00YoS1;Q10Q11Q!sP%<O1S1=O1pB1000S1>Q1>g00IRS1?g03Eh!t_$]NS1@f3f2O2g00<8S1Ag01?eS1Bf4O1Q!s5$ANS1Cf4f3O2!s7%C5S1Df3!sF'D`S1E!sF/FIS1F!s7%g01H3S1G!s4%!s$'g03G3S1Hf2!s>$3g03H@S1Ig02D_S1Jf5f4!s<$IMS1K!v`&f4O2Q1@f8f6O2!uM%!s+/f0Q1Bf6!tc$Q1Cf7f6!t^$Q1D!s<+E!s<-F!s2'G!s/%!s$'!se&8f7!se+7!se+!s<,F!s2'G!s/%!sc'Hf6!s7$3Q1IQ1Jf9f8O3Q!u;,8!u;%<f:!u;;Cf:f9!tJ+:!tJ+;f:!tJ+!s2&G!s/%!u/-Df;!sW+<f;!sW+!s2&G!s/%!ty':!s5$!ty'=f<!ty0<!ty%@f>!ty;Df=!t<+?f>!t<+!s2&G!s/%!tk+Ef@f?!sK+!s2&G!s/%!t_%>!s3$!t_'Af@!t_0@!t_%DfB!t_;EfBfA!t0+CfB!t0%!s/$!s=+DfC!s=%!s/&HfB!s1$!tE'EfD!tE0D!tE%HfF!tE;FfFfE!sz%GfF!sz%E!s1$!sz'HfG!sz0GO2fDQ1BfK!|T&03DS1LQ1?g02hfS1Mg002fS1NQ1NO2O1S1Og03JbS1PfL!}r$5SS1QO3!sd%c9S1Rg01KES1SQ1LQ1;Q1S!sN$b3S1TQ1RQ1Sg00bGS1UQ1Rg00cWS1Vg00djS1WQ1SO4S1Xg00efS1Y!sW$VQ!s?+Zf1g01M4S1[fNO1O6g00gPS1\Q1Sf0O2S1]!tZ'h2S1^g00W>S1_g01NGS1`f1O1O2S1a!wK$LQ1Ng01RXS1bQ!sC%g009kS1cQ!#5c3Q18!#5^$dO1!s$'S1eO2Q1_O3S1f!tE%FYS1gQ!t@$QIS1h!t@%!t=$gg009NS1i!t:+1P4S1jQ!sL&1S1kO2g01WCS1l!#7X'O2S1mQ1Lg003^S1ng004>S1oQ1Q!so&Q1kO3g007=S1pO!#58'S1q!y3%i201rpB1120i213rid!s3$!|B%RQ1S!s+'!ww+Q!wr'Q1XQ1Zf3Q1[fPO1O6Q!w2%!t,$rO3!sZ>2Q1[fQ!sZ-!u@$sO3g01S8S1t!sb$Rf5f3O3!w@$E_Q1gQ!v>%5O1Q!v9%5!v9%uO2S1vg01ZCS1wf3!vu%!sU'3!sU+!#:L%xO2Q1w!sc$2!|?'S1y!|B/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vQ$M!u^$NO2S1zg00`cS1{!v#'{!v#&zQ1{Q1Ug00ZQS1|g00b[!{4'Ng00d0S1}O4S1~g00dI!{O-NQ1}g00eHO6S20Q1{O4S21Q1YQ1|Q1~Q!s:+2f1g00f?S23!{s%!w-${!{n$24!y$$`IS25!wY$S!{X'!ws8g01LWS26!uO%f3O3S27!xb-]O3S28!{+%!{C%OWS29!sU/:O2S2;!sI'iQ2:Q!|+%!w\$0!w\$2<!{q&L!u]$b!sK,_!}m$Q!y'$g01SQS2=g01TbS2>f0!|:$V2S2?O3S2@O1S2!t5%wf0O1!xq&0O1Q2!#9~'!{g$2BO2pB0120!xq'i262a!{r%6i271a!s1$7Q1zg034`S2C!vC&2C!x7+2CQ1U!wC,2CO4S2D!wW0!s:%Ef1g0360S2F!wW,2C!wW%GO3Q!wR/!vm%2@!s+$!vV2cQ16O1S2HO2Q!vR%!vO-!s<$1_!~F'S2I!u[582gh!uP$8i291b!s1$9!#;J&@fMfKO2f0!s}$OQ1PfNO1Q!#7m%!~jD1!~6-]O3Q!#3l&!#3g$!#3`WS!st%!#3VET!sP%sO3Q!~'1!}}%!}u%!}o%!}g-!}C%!}W621Q22f1Q23!uH&24!wm2!t^<Q!|/%S!|/-JQ!z/5!z%%!y|+Q!yw:2DQ2Ef1Q2F!tW'!yF4JQ!xX5!xR%!xM1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-K!x0hR!x0:K!x0FQ1@fQfO!}U%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-L!x6hU!x6:L!x6H!w>PX!w>LY!w>|V!w>YX!w>-M!w>hV!w>:M!w>DQ1@fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-N!wDhY!wD:N!wDF!ubJZ!ubY\!ub-O!ubhZ!ub:O!ubBQ1@fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5BN!s%$gQ1if1!#Fv$PQ!#R&02Qg03L6!#W%&\f2f1fDf0O6pB0000i2:1n!t1$:!s+$7!s{&!s^$MT!sW%O3!tK-:!uy'NQ1?g00nKS2RO1g02CPS2SQ1Jf^!t\$4S2T!tk&2g01><S2Ug02\2S2V!#T0$O2!t|3Wg03Ni!sj%`f_f3!t~$HfGf4f3Q2UQ2Vf2O1O1f0O3O:i2;2HB!u/$;i2<1H!s1$<i2=2cs!s2$=i2>1A!s1$>!u%%Q2RO1Q2TQ2WQ!t}%!t5$O4!#3f3=!s+$>g01^\S2XQ1Bf^O!#bI&^f\O2S2Y!s5$Df\!s?&E!s?'Z!s5$F!s5'[Q1G!s2'!s'$]O2S2^O2S2_O2fWQ2XQ2YQ2_!{w$!te$]g03PCS2`g03QeS2a!z^$4Q1Ag03SRS2b!sL$Q1iQ2`Q!#Y;0g00;SS2!s:%!#TR$2!#Y@%S2e!s,%fO2S2gg03T^S2h!t'+Q!s~?Q!sy%2c!s/$!t#&iO1S2j!#ZF+O1S2kO2S2lg03V4S2m!u0/WIS2n!t0G!s+&!t3&oO1S2p!t3/O1S2qO2S2rg03XTS2s!u:-!t0B2cQ!ss5tO2S2ug03YmS2v!ss&!wR&!tz@j!sp3wO2S2xg03[DS2y!sp%!#S,&Q1Cf_f]O2fS!z>'Q2`Q2af`!wH1`Q2gQ2hfa!s=4lQ2m!s=-n!s=&rQ2s!s=6uQ2v!s=&!t>%`Q2xQ2y!s:%!te,!t/'a!tF&b!tF1a!tF&b!t/1a!tF&!s=5!tF$b!tF-a!tF&b!tF,Q1CfcfaO2f0!t5&c!tL&d!tL1d!tL&e!t51d!tL&!s=5!tL$e!tL-d!tL&e!tL/!t,'e!t,&f!sn1e!t,&!s=5!t,$f!t,-e!t,&f!t,'Q1Cfgfe!uQ-g!t3&h!st1h!t3&i!s=4!t3$i!t3-h!t3&i!t3,!sU'i!sl&j!sl1i!sl&j!sl-i!sl&!s:$!tw%kfi!tw%!s[$k!sr&l!sr1l!sr&m!sr-l!sr&m!sr'!sS'm!sS&n!sS-m!sS&!s:%1Cfofm!tE-o!sY&p!sY-p!sY&q!s:%X!s=,!|A$r!tp+b!s=&!yS$!s=$S2z!s@0!wB$!s@&{!tw,p!uc&!s@&|!s@0!t^$!s@&}!ta2!s=&~O2S30O2S31O2S32O2fD!tl,fAg01_7S33!#dl&!#6N<!#6Z/!s;-2dO1S34!#3k135O1S36!s2%7!sA18Q2Ug018RS39Q!s%~!s%~!s%Yg0191S3:!u}%;O1S3<O1S3=O1S3>!v='?O1S3@!vn3A!s71O1S3B!s95C!s95D!s95E!s93!s$SS3FO1S3GO2S3H!#A\0!y_&38Q2fO2S3I!sE1g01`KS3J!#DL,Nf0i2?1xpB012?!s9%!#qC$a0Q1g!#Dj$O1i2@1y!sJ$@!sP%S3KQ3HQ3Ig01aNS3L!sz'!s%/i!t-$!t%'!s19i!t?'0UYS3M!tJ%b4S3N!tX+bWS3OQ2PO4O2i2A1m!sb$!#C@$:S3PQ38!s%$MQ1NQ38O2Q3GQ2fg01c;S3Qg00\oS3R!tg,2UQ2U!t_:3R!so&2Uf0O1!#H3%?S3SQ3FQ2f!sD'fO2O<OB!w#/!s20!sM%!#FB03TO<p-0!ue%HFS3Ug00HfS3VO1Q1?Q3VO1g00JPS3WQ1Nf!sZ$Xg00KLS3YQ1N!sE$KjS3Zg00LNS3[!s;'M9S3\g00MXS3]Q3]g00N8S3^g00NXS3_Q!sQ&Q3\Q!sG$Q!sB$O`S3`!sB:PDS3a!tz%R\S3b!uF$!#w67!s%U!#4o+!s%1!sA>!s%0i!{o%c!s,%d!|15eO1!s$cS3fO2g00R5S3gg00QRS3h!u{$3O2S3iO4g00AFS3jO7g00S?S3k!vi7f3O6O7S3lg00ScS3mQ3]O1Q!w>9Q!w9'PoS3n!{7$b!{='S3o!s4&!z<$3S3pQ3gQ3iO4Q3jO7O8g00TE!s},^O2S3qg00Tgf0f2!zR$nQ1pO!#o-$ng00V3f0f2O2Q1pO3dg00V_!uY$_f1O3O4S3ri2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!|E$Ei2F4__p!s4%F!{b%Q1AQ1gQ3ff0O2!{J%s!s7$If1!#R&/E!s+$Ff0Q1g!|v1!zD~!s%&!yWgO2S3t!u//ftO3S3ui2G7__arith!vR$GO4!#7_,UQ2V!#@N&!zD$v!#Rj2e!#tO&`Q!sC6!#AB%zQ32g03\aS3wQ1Jfofq!#A:-f=fYfXfEQ2gg00l>S3x!vu$5O1S3y!#>b$^<S3zQ1:!#Am&2!uI%{g01[WS3|Q3RQ3zQ3Rg03^7S3}Q3:Q3EO2S3~O2S40Q3R!ty'gQ3xQ!t#$!#6T$S4!#U93!#7v%42Q!t%&EQ42Q!#AT'3I!si+Q3EO1S43O2S44O2S45!#6g146!s[3!yI/2oO1S47O1S4!$+x$49O2S4:O2S4;!#<?1!#;s2!#;n+3KQ45Q4;Q!#;B^3P!tq$I!#:[&IO2Q44Q4:!s|93x!s|E!sJ$!sS$!sy%!sb+OQ3x!#=f%4!w4&!#<2%Q3y!s%$!sW%yO2S4<Q43Q49Q3QQ!#<$KS!wy$9!sn&49!#;h$S4=!#;m>!#;Y'Q3UQ!#;O-Q3XQ!#;;%Q3Z!#6&8lQ!#6LFQ!#6G%pg01lCS4>Q!#6U+!uc$?!s4&!u%$3S4@O3!#6W1Q3qQ3r!#5Y$!#5M$!#5D$!#5<$!#54/!#4{$4;!#4{8Q3u!~R+46!~$+gQ44!~E540g03^SS4AQ3EQ3!z_$BO6Q!}L$g03_2S4C!wf$:!}<$28>S4Dfsg03_Nfs!|{+O2i2H1i!tu$HS4EQ3~O4O2g03`^S4F!sh&!s>'6!}j-{!#3e43O:Q2XQ2{Q31Q!#3b/!#M\&f9!#3b&l!}i-!#3P$m!#3P,4G!~H&!#30/lQ!~y=H!~y-H!~y,!#68%kO2S4I!vh$S4J!~q3K!sS&4IQ!~I%L!~IPJQ4L!~Ic4IQ4!~I'4!~I,!|/~!|/Q!s+%!#?K'kO2O3Q!{thL!{tFKe!xq-!{t8Q!{d,Q!{_013OS4Mg03a=!{]/1!{X'N!{X&Q!{S,N!{S2lQ4G!{S=|Q30g03bLS4O!{X-!#Ut&f5!{X'r!{R'=!#V7&2O1S4PQ!#;u,Q!#;p%CO2S4QO2S4R!{f-r!u6+!{j9S!sq'CQ4S!{j4qO2S4T!tS$CO1S4UO2S4V!{r3W!{r'TQ1cQ17O1S4XO2S4Y!{zPVQ4Y!{zdTQ4T!{z'TO2Q4UQ4X!#9nRC!sZ$!sk%XO2O<S4Z!|c~!|c^q!|c$!#9f%!w:$[!|nfY!|nFW!|n+rQ4U!|n6RQ4AQ3C!#9_%\!|y&=!|y'=!#Cp$caS4]g03e2!|y8^Q4Q!|y/=Q!s9'6!tM-P!|y=}Q2~Q!|t0!#_P&f1!|t'u!|t-v!|t,_!#9F&!|^/u!|^B`!|^-`!|^4tO2S4a!vN$S4b!|V3c!|V'a!x:&d!|NPbQ4d!|NdaQ4a!{a'a!|N+!{e~!{e`t!#9J$!{Zgd!{ZFc!{Z+u!{Z<!{O8Q!{J$fE!{J8e!{J5e!{J2uQ4_!{J8fD!#gJ+f0!z-4wO2S4f!{E$AO1S4gO2S4h!yl2!z3&fQ2HO2S4i!z3PhQ4i!z3dfQ4!#^H&4fO2Q4gQ2H!#7[RA!sZ$!#_5$H!#_5B!zq~!zqBw!#7X,!w7%j!z|fi!z|E!xU,!#Uj$y!#Uj'4k!#Uj;xQ!sC6O4!s$,Q1CfrfpO2ei2I2C6!tk$Ii2J2C5!s2$J!#P3$n20010!s#$12!s/&!sF$<i2K2C4!s2$K!sR+1!sR;L2C3!s2$L!sREM2C!#7>$M!sREN2C!}G%N!sR=Q2X!$&`&2^Q1!$%u-gVS4lg01g@S4mQ2Rg012AS4nQ4MQ1_O1O1Q3UQ2RO1O3S4o!#sQ%!se+i:S4pQ!s`&3jcS4qQ4]!s`6r!s`3l1S4s!s`'2:_S4t!tB$e!s`3u!s`3mYS4v!s`%Q!s[$g03o?S4w!s`3x!$$',4w!sX+g040gp,4RN_!tu4y!#{?+Df]O1fO!sh&_Q4lQ!uv1`Q4pQ!uO1`Q4sQ!u$1`Q4vQ!tY-`!tY$y!#|O/!s?$a!su5a!su5a!su2a!su/Q1DfaO1f0!sC&c!sy5d!sy5d!sy2d!sy1!sM'e!s`5e!s`2e!s`,Q1Dfe!tY-g!sd5h!sd2h!sd/!sK'i!sK2i!sK'Q1Dfi!t/-k!sO2l!sO'S4z!#{\+l!x55l!vC'S4{!s<0!t~%S4|!s<0!t3%S4}Q4zO2S4~O2S50O2f@!t%%f=Q!#zh7!#lD$!#y}151Q2UQ3=O1S52O2S53!#;%75!#fj$4O1S54O2S55!#;1N53Q55!#;1b51Q5!#r+&51O2Q52Q54!#;1R=!sZ$!sk%4!#;1~!#;1Qb!uM+!s1&4!#;3$!#:{`55!#l8;!#j/1pO3S56!#;81!y3%2VQ4o!yC%7!#;4:4lQ!sC6!#ix$4{Q50f@!{K%f9!z[0!#lR$!$&0112Q35O1S58O!#l71S59!zm$9Q!#~}%5:O2S5;!zr99!zr$3O1O2S5<!zoP;Q5<!zod9Q5!#eZ&59O2Q5:!t_'!ztS!uf%!sd,!#zq$!uS'O<S5=!{-~!{-U9!{-+!wH->!{6f<!#C39!zy59!zy'r!y?%?!zy<pQ!sC6!zy&|Q4~f@!#70$f5!#6V>!s%%!$1b$!zq1@!zq$?O1S5AO2S5B!zl9@!#iz$5C!zgPBQ5C!zgd@!tL$!zg%@O2Q5AQ3y!zbS?Q3yQ4<O<S5D!zK~!zKU@O2Q4?!z;fC!z;L@!z;'u!xq%E!z;<sQ!sC6!z;&}Q4zf@!#>/$f1!z;<!$Gs1!#6H2!$9J1!z^5FQ!zV%G!zV9F!zV&H!zVPGQ5H!zVdF!tL$!zV%F!zV+!yu~!yuWF!yukH!yuLF!yu'x!x0%I!yu<vQ!sC6O4f@!#Er$!#XF/!yl4!yW%!#<t6J!yI&K!yI9J!yI&!#r7O5KQ5!#r7c5J!tL$!yI%J!yI~!yI`J!yIkL!yILJ!yI'y!x0%M!yI<wQ!sC6!#W\+i2O2G!#WF$Oi2P2G!#V~$P!#WRDQ2G!#V~$Q!sRER2G!#V~$R!#V~DS2G!#V~$S!#V~@2ZQ2]Q1|!$b:5|!$b:1`!$b:'fNf2!s}$3!#SW,g01<nS5Nfaf2O2S5O!#Ub-Q1ig02ElS5P!%3Y$2G=S5QQ19g02G!#UM,2S5RO2O1O1!se-Dfag02I4S5S!%4V$!sD,nQ4Mg02JDS5T!$_B%1Q4oO3!s$$4Q1A!|:$!%,#%f0O2Q1^f0g00hNO!tv$U!u7&b!|`$iQ5Nfcf4O2S5Vg00jlS5WO2Q3xg00l[f!tp$XO2g010hS5Yfcg02KVS5Zfcg00i^S5[f4!sn$WQ5XO2S5\!#VQ$!$_N&i2T1k!zQ$T!vY'!sU$O!$8G5!$>:0S5]O2!#Z:'LlQ3Cg02N:Q3C!#3P$!#Y#'5^!#U}2aQ5Nfbf3O2S5_!w`2Q5Pf2O1Q!w@8bQ5Sf2!w;5Q5T!$bo$!w67!vs+c!vs,df5O2S5`Q!vn$5XO2Q5YfdQ5ZfdQ5[f5Q!vH3!vC0a!sm$_Q!uz$!uV%g02?dS5afcfaf4f3O4!#YY,5`!u\64!u\;dQ5Sf4!u\94!u\Df!u\,gf8O2!uY1gQ5ZfgQ5[f8!uYAd!sj&ef6O2S5b!ub/!tA3g!tA,hf9O2S5c!tD1hQ5ZfhQ5[f9!tDAe!sm&ff7O2S5d!tD,Q5afgfef8f7!vy$!tN/i!tN,jf;O2S5e!tN1jQ5ZfjQ5[f;!tNAh!sm&if:O2!tK,g01I]fjf;f:fcf9O5!$maJ!%8k&<O3Q1[fk!$r'+5f!sa'NQ5Nfkf<O2S5!vh%!%7>%9!sc,S5hO2O3S5i!#3E'Q5hO2S5j!s7'iQ5h!%8g$!%9$3!s?'!%9$&2A!sE$^Q1_!t;&O2S5k!sZ0!tS&!s^-!tj0<!#9w2S5l!vv%S5m!w#&2O!$pE'!vNS=!vN%l!vN-n!vN0lf=O2S5o!vN7=O3S5p!vN%q!vN-pO2S5r!vN-p!vN;p!un-!uE5Q5aflfjf=f<!zI%!uLK?!uL%n!uL-s!uL0n!%Mo$!uI5?O3S5t!uI%u!uI-tO2S5v!uI-t!uI;t!uI:!u1J@!u1%o!$~I'S5w!u10o!%OJ$!%Hv&!u1,@O3S5x!u1%y!u1-xO2S5z!u1-x!tp&k!u13x!%@~5Q2=Q2>!t8%!v;${O!$rY$!%Kl$fQ1!uZ-!u^$5afpfnfAf@!w{%!ujEB!uj%q!uj%\Q1Sf3!u>%|!uq0r!%QC$!uq$4!uq/CO3S5}!sY%~!uq-}O2S60!uq-}!%C}-4O1O1S61!u}3}!u}=4!u}'62!u}&!~:'4!}R$63!sq0!tv&!~:64O1Q!tH%!~:064!vk2!uu/s!%Sm$!%KH'!uu+DO3S65!uu$66!uu,65O2S67!uu,65!tY&u!ui2!s?+!ui65!ui+8!ui25!u%%9!ui35!ui4v!u]3:!yH3tfrfEfD!yH+!ug$u!%V#$!ug$7!ug/FO!y6%6!%Eq'_!sC,GO3S6<O2S6=!uq-<!xh/!$M9$6>!u}3<!u}=8!u}+?!u}28!uI%@!u}38!u}/S6A!xk,8O1Q!tK%!v41B!xi4!uP1HO3S6CO2S6D!uP-C!uP/9!uP%E!uP3C!uP=9!uP+F!uP29!te%G!uP39!{:99O1Q6!#Za3S6H!xY1xfvfIfH!xY%!uW1JO3!uo,i!s>,KO3S6I!u^/<!u^%J!u^3I!u^=<!u^&!u[2<!ts%K!u[3<!x,1L!u^,<O1Q!tH%!u^1M!x'5!u:-LO3S6N!u:/=!u:%O!u:3N!u:==!u:9=!tO%P!u:3=!wo9=O1Q!tE%!u71Q!wm/|fzfMfL!wm+!uA-NO3S6R!uA/?!uA%S!uA2!sX+OO3S6T!uN=@!uN9@!tf%U!uN3@!uN9!s=$!t^$@!t^%V!uZ5W!wi0!tw4PO3S6X!tw=A!tw9A!t'%Y!tw3A!tw9A!tw+A!tw%Z!tw5[!wQ+p+01Af~fQfP!#5v,!u+/RO3S6\!u+=D!u+9D!t8%]!u+3D!u+9D!u++D!u+%^!u+5_!v{-!tO-E!tO9E!s[%`!tO3E!tO9E!tO+!$sw$!tL4a!vP-Ep+01CfUfT!vS%!t\-G!t\9H!sk%b!t\3H!t\9H!t\+H!v,%c!t_5d!v'+!t3'I!s?%e!t33I!t39I!t3+I!ui9f!ug+Ip+01GfYfX!ug%!t@'K!sO%g!t@3L!t@9L!t@+L!t@9hO2!sq3M!sq9M!sq+M!sq7!u-&Mp+01Kf]f\!{D11`fO!s~9P!s~+P!s~8!$,8&p+01NQ5Np+01Pf`O2S6i!#Uv5_!#Uv9!s]$Q5Sf!s|$!#Uy4_O!#Uy0S6j!#U|3!sj%1!#S<%p+01RfbO2S6k!#S?+S6lQ5Y!sB$Q5Z!s-&[fb!#SH%S6mO2S6n!#SN0S6o!u[/1iQ6iQ5]O2S6pQ5^O4S6qO2faQ6iQ6jfZ!#iT+6iQ2UQ3BO1S6rO2S6s!v]2!sM+1cQ48O1S6tO2S6u!sM2!#i9?6sQ6u!#i9b6!tT$!#i9$6iO2Q6rQ6t!#w4RB!sZ$!sk%t!$-fEg01c`S6v!#6]+`O3Q1efEO3S6w!ue$_!zU$S6x!s4'!#73,a!sT$O!%lG+6yQ6vQ1`fR!{5&S6z!s^'!s;$O2Q!sp/1`fT!sP&!#iI,!sp${!vk34mQ3Vg01g`S6|g01hLS6}!%#I$i5S6~Q1NQ3=O2Q!s<$Q!s7&;O2S70!s:1!$+w%2!s6':O2S71!{>$72O3S73g01k0S74!#bS$3VO1O3S75!$}|-2S76Q1NQ!s+%!$~0$4O2S77f2g00JnS78Q1NO1O4f1!sL05O2S79f3Q!sG+S7:O4S7;!#n6C!#n'EhQ1NQ!%AU&2S7<!s9'dO2S7=!#n>%!${P$2!sL+>!#nN%S7?!#oA+!tSW!$+-$_O2S7@g01k\S7AQ7<!t,+B!t,a!uZ-1!w4$C!tA'eO2S7D!uU%7=!t>+E!t>aig02S0S7F!tI&7<Q7CO3!t,+G!#rgOi!t{&!}S$3S7H!t{$!wB'O8!s$%!#rp@i2U4__x!#[~$Ui2V4__x!#pq$Vi2W4__x!#qS$Wi2X4__x!#qm$XQ!#4J2gQ1if2f4!$}\%7I!#<6$f3O2S7J!sF&!#S4$f6O2S7K!#:O$f3!s?$f6!u:%!#JL%f4!uL$f5!}~1!s+2!#t[&U!s+$V!s+$W!s+$Xf0!#;/%TO!#[2/cO3S7M!#30'!#4p,!#9[$SfcO2f3f8fDfLO9S7N!#u\$i2Y6__sat2!s6$Yi2Z!s6%3!s6$Z!#u|'!#8s$2VQ6j!#<Q6!$&v%6oQ6qQ1NQ5UfcQ6lQ6nfX!#t%$!$U\/1iQ6k!v%$Q!$}&$2eO1S7Of1O2O2S7PQ2UQ3DO1S7QO2S7R!#:077PQ7OO2S7S!#:$N7RQ7S!#:$b7!s%$!#9;$7PO2Q7QQ7O!#:$RD!sZ$!sk%O!#:$EQ!#9{-b!#9{$GO3!#8{/7M!#8w/!#9`%!#96&!#9]+T!#9]6V!#9]7!#|G%!s%24mQ3VQ6|Q!#9V'^!s-%jG!uG'!#91&>O2O3Q73O3Q!#8|0!$#4'!#8t-77f2!#8S%6O2!#8g$:O4!#8EC!%7f7Q!%3v98O6!#4;@7>Q7A!$<X+!$2V'4!$I['S7TO2!#4D&7!#7Xe7C!#9|&oO2S7U!#7M%!#8e&!t0`7@Q7AQ7C!srg!t|&=Q!#9@'U!s}hiQ!#98+CQ7=!#98'!$]pT7HQ!%%9-!#3,$VQ7>O!zC$V!vy2!#9K&!$,?GU!#9=$!#95$!#9,$i2[4__x!$\V$[!s+$F!|D91Af6Q1^f1Q!yT$!#4y%f4f6O2!&CT$^Q1_f5!s@+7!#9R$8O!&&6%f4!s<$f8!|b$!#6P,f5!#6O'7O!&B<$!un$f7!#9c?!#9iC!s+$[!s+$!%9]&_!#CJ$W!#:&%V!#:&0eO3!#3R'!#4o+f4!#:%%UfeO2f3f5f:fFfNO<!#:$$!#9v$!#9l2lQ7Q!#9b3!sC,!$1/%!#Na0Rg029OQ6m!#Nd0!sE/;m!sE@==!sE4!$,8$161!s@%1!s@44`!s@4!$]U$2>L!s@,!$&{'!s$-!#<=6!uY36n!#<d9i2\2Hk!z0$\!s+$TfaQ6pQ5^fU!#OI,p!$r<$7X!#OA8p!$r9$7!${aO7XQ7!${ac6pQ6p!#NL&p!$r9LQ6wQ6yQ6zQ!#Lr4!#KI+Q!#JLD!#IAD!#H\D!#GfD!#G%Q!#G/05]!$sW/!#G1Q!#4b:!vT4IQ7JQ7KQ!#F'&!#F-$!$34$X!#F3^Q!#ED&!~B9p!{J&5^!{J:O4O4!#[b%Pp+01Nf`f_O4ei2]3RBC!uE$]i2^4RBAL!s4$^!$;MD_3RB!s3%_!sSE`2NK!s2$`!sREa3Sa!tT%a!$<ODb3Sa!$<P$b!sSEc3Sa!s3%c!sSEd2Ca!s2$d!sREe3Hr!sS%e!sSEf2!sR&f!sR712?000i2g1e!xV$gi2h2A!#N8$hi2i2A!#NR$i!t7Ej2A!v9%j!sR'1!sR62120i2k2H!tc%!#5a$!#<w$7Q2ZeQ2XQ2[Q2\Q1|!%yk5|!%yk1`!%yk'fJ!$@,'25Q1=!s%$!$;O,_!$;#0g0423S7Z!$;+2qf0!#8F-S7[!$8J$LQ1Ng043CS7\Q5QQ1<!$?=$cQ3cO1S7]O2S7^g043aS7_!s|$3O2i2l2w8!uT$l!$1S%!tg1bQ5!#;W/fcQ7Z!&J^$O1Q!tK/Q7^Q7_!sA$3!$0/%lg03:WS7`!$;R/!t,/dQ5b!t,0eQ7Z!&K>%!t,85!t,%!sh,eQ5d!sh0fQ7Zf6!vS3!#;s2!s|+!vK'1O2Q7]O2Q7_!sd$3Q7`!$9^/!$;$&5c!t=0hQ7Z!#}9$!t=/3!t=C4!t=-9O1O3g01]b!wD3iQ5g!t<0kQ7Zf;!v==;!wD/f5!$o2+hQ5e!sp0jQ7Zf:!u-35!u-C5!u--:!u-%38n!$;X;!$:{$!$:K$!&H|$!$:F1!&Ht,!#la,!s?'!#sr&5kQ5lO2S7aO!$$P,!u\$!$9J2!$8m$!$8=$!t@&!$880!t@:p!t@-!t57!vf&jQ5o!vf0lQ7Z!#}z$!vf/7!vf3!$8l'!$87$!$7b$!tn&!$7]0!tn:t!tn<!sj$w!s+$y!s+${!s+$!$6P0!sc%!$6P5!w-01a!$6,1!ul&nQ5NfpfA!$I_&!ur&pQ7Z!#|2$!ur/;!ur6!$6#$!$5R$6!tR$!$5M1!tU$!$5A6!tn063Q!$400!s;$6!s+$8!s+$!$3T0!sc%!$3T5!s|19Q!$2O-!uj&rQ5NftfE!uj2tQ7Z!#zw$!uj/?!uj6!$2[$6?!s+$!$2I0!ud%!$2=5!tf1@Q!$1%-!s9$F!s+$!$0m0!st%!$0a5!st1GQ!$/P+!uZ&vQ5NfxfI!uZ2xQ7Z!#zL$!uZ/C!{:7!#{9&;!#{9%!tg'_Q6I!t_&!tu%I!tu&!$/x5!tu1KQ!$-g+!st-N!st0!%2t$Q!$-Z6!st1PQ!$,L&!ui&zQ5Nf|fM!ui2|Q7ZfL!ui3G!ui7!t^%R!t^0T!t^&V!t^3T!t^2UQ!$+P&!sd-X!sd&Z!sd3X!sd2YQ!$'=$!uB&~!#Ra%AfQ!uE1!s;$Q7ZfP!uH3K!uH:iQ6\!t;&jQ1hfC!#]$$b!t`2!#TC'SO3!tj2]Q!$&{$!sV9T!sV4`Q6a!u@'p+01C!uC&EfU!uC5EQ7Z!#bA$!uC/O!zP9!tI2V!tI4bQ6d!tw%6eQ6f!tR,G!tR&IfY!tR5IQ7ZfX!tR3S!~X7gQ6hf]!ss&Lf\O2S7c!sv3LQ7Zf[!sv3V!sv1S7dfR!#T#+7cQ2UQ3@O1S7eO2S7f!#i@8c!#bB&!$Dr$7gO2S7h!#T<OfQ7h!#iMccQ7c!#h`&cO2Q7eQ7g!#iMR@!sZ$!sk%g!#iMR\!xl$!$PV$!$=c$HO!#i,'!y<-]!y<&!#i_'!uk2!#hm0!#hX&<O2S7iQ72!#hYI!#yr$f2Q77O4S7j!#zC13O2S7kf5Q79O4!#hqE!#e+G!#g&%iO2S7l!#UI1!#f6fUQ!%B{&7l!#f6s=Q7U!#f6X!#X<&!yI$!#X76!#X5k!}&$f4!yU$!#e@$LQ1Nf2!#e_$5!#e/+f3!t\$f4!#XH9!#wOFO!#dK0^O3!$47'!{m-!#4$$Nf^O2f2f;fGO8!#Y%$i2m!#w7$9!s6$m!#Y,'!#3`$2VQ7d!#Y,9!#5}+J!~7$dO4e!v2$]!s+$!#XrC!s+$!#XkEn3Sb!#X?$n!sSEo3Sb!#U+$o!#UXDp3Sb!s3%p!sSEq2Cb!s2$q!sREr3Hr!sS%r!sSEs2!sR&s!#X?<!#X:$f0!$q}$t3H!#TS%ti2u1R!s1$u!w6Hl!t2B0i2v2H!t^%v!s+$!t7%9Q2[e!yz$!&drC`!&R?+5{fJ!&OK%0O4Q1Ag0457S7m!#X2$1`f2!$;a'!$km$4!|X'!#Co%!$%L$n!#o9$61!#?7$Lg046BS7og047US7pg03BeS7q!$hc$!'4i$48hS7rf1!#6{$Ag04:;S7sQ!$gs&1`f6O1f3!#=o$1=Q4]!t\$3UQ1=O1S7tO3S7!%Dc%!tZ%!tK$^f2Q1cQ1dO1S7vO2O2S7w!}w1i2w1v!}^$wi2x1o!s1$x!#?H$!ur%bQ!&|U&x!ui/!u_'1u!u_&Q7oQ7pQ7q!$io$!tP$!uK-Q!uF%!$lH$`f7!uF&!u+$!tc3!t^%!tY%g04;IS7xfdfbf5f4O4f0!th&dQ!$X`&u!th76>!th4if:!th<!#sB$`f:!thKfDf8f7f6!#JX%!$DB&7O!#Oq2!$YY%1!$Ja/!#=\$h!sU-g!v9,!y~&7!#A8$y!#5$2!t%$nQ!'+9'7O1Q7yO3Q!'+4-Q!#NE$1AQ6A!t@08!t@'6B!so3!$Y4%!so/Q7xfifgf:f9!$Fz0:!u^7;!u^<;!u^4;!u^+;!u^%z!u^C;O1Q7z!tm11AQ6L!t80<!uV+M!sg3!$V]%!sg,Q7xfmfkf>f=!$GH3>!uB<?!uB4?O1Q!$TQ$!u6?!sL&!tM-!s|/@!u-+W!s_3@O1Q6V!s_+Q7xfqfofBfA!#O>,1hfB!tg4CO1Q!#Ly$!tg?!sL&!t-+1AQ6_!sK3DO1Q6^!sK&Q7xfufsfFfE!#NG,1`fF!xD+F!#<{6!s{3G!sU+GO!}G&pO3Q2X!~B&vQ!$Ou%6c!#4+7!sa$J!t8%O2S7{!~N0{fL!~N2S7|Q!~Q+z!u&&L!~Q%S7}!#4>G=2Q1Jfw!tj/fBf^O!&c8&7{Q7|fE!#9D/!t@&{Q!t2/!s>,|!tX&MO1f4!#85-3O1Q7tO3!#8&-!$%R$f3Q!#7z$!sl5NO1f5!sl/4!sl07WQ1^f4!se&O2f0!sf&~!sf&OO1f6!sf/5!tT66!tT%6!tT'2X!sl%p+01@!so&QO1f8O2S7~!sr,7!sr&S80!su/7!su%7!su&g04>I!tb$p+01A!s{%7~Q80f1fhfTQ7~Q!%r3'80O2O1S8!%?d,7~Q5:O2S82!#Pt8~!%Ij,83!#PlN82Q83!#Plc~Q7~!#P#&~O!%N4/!%M<C!$:#%QO!$:#2Q!u4$!$:#1SO!$:#F!#P217i!s/'0Q!$Kp$!#P2Ajf1Q7k!$9Qr6!$9QH!$63'!#O|g3iQ!$9#v!%<1'!$%5W7>O3Q!%QS&!$6k1!#OtW!$6S4Af4Q1^f1!'RI$!|7%f1f4!$6L/!s@+Q1if3!'R3$!|W'!$%M;!#P'<!$5]+:O!#`N&SO1!{[1f:!{-&f8f<fH!#Ov+y!#Ov$1!s6$y!#Ov+~Q8!#9o3eO3O9f0O4i2z2H!#JN$zi2{2Bt!s2${!#KZ11!#|H17i2|2Hc!sR$|i2}2Ho!s2$}!s+$w!s+$xO4Q7x!$q<+ei2~2_!&ri$~i302!$'$$30!#P'C312L!s2$31!sRE23!$'s%32!sSE32!$'r$33!#OU>2127!sX$;i343HWr!sY$4!sY=i352r!s_$3!$Of$\i362H!s^%!$#j$!tQ%1Q2\!%C/-372T!zn$37Q1@f]f[O2ei381D!s;$8i392WG!sm$9i3:2WA!s2$:!tY'1!#Qc:3;2DJ!sR$;!sRE<2WR!sR$<!sRE=4Hres!sT$=!vbB<i3>2H!}#$3>i3?2WM!s2$?i3@2M!}K$3@i3A2S!y;$3Ai3B2G!tX%B!x:EC2A!sR%C!sRED2G!y:%D!sREE2CX!sR$E!sREF2WF!sR$F!sREG1!v%%Gi3H2m'!s2$!|+%Ai3I2s!}@$3Ii3J<CEIL_RANGE__!xw$Jo").
Qed.

Lemma rmrep_set_tick : forall st m t, rmrep st m -> rmrep (set_tick t st) m.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m t (WF & CX & GL & AR & GR & SH).
  split; [exact WF|]. split; [|split; [exact GL|split; [|split]]].
  - eapply rmrep_ctx_ext; [reflexivity | intros; reflexivity | exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [intros; reflexivity | intros; reflexivity | exact (AR a ar Ha)].
  - intros b gh Hb. eapply rgroup_rep_ext; [intros; reflexivity | exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity | exact (SH rid r Hr Hk)].
Qed.

Lemma rwr_at_bytes_exist : forall m a n,
  wr_at psegs m a n -> 0 <= n -> (a + n <= 0x10000 \/ 0x60000 <= a) ->
  exists bs, length bs = Z.to_nat n /\ bytes_at psegs m a bs.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros m a n (A0 & An & W) Hn Himg.
  assert (G : forall i, 0 <= i < n -> exists b, mrd psegs m (wa (a + i)) = Some b).
  { intros i Hi. specialize (W i Hi). rewrite ref_wview_overlay in W by (rewrite wa_unsigned by lia; lia).
    rewrite ref_mrd_overlay by (rewrite wa_unsigned by lia; lia).
    destruct (m (wa (a + i))) as [b|]; [exists b; reflexivity| exfalso; apply W; reflexivity]. }

  assert (REC : forall k, (k <= Z.to_nat n)%nat -> exists bs, length bs = k /\ bytes_at psegs m (a + (n - Z.of_nat k)) bs).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
    - destruct (IH ltac:(lia)) as (bs & L & B). destruct (G (n - Z.of_nat (S k)) ltac:(lia)) as (b & Hb).
      exists (b :: bs). split; [cbn; lia|].
      change (b :: bs) with ([b] ++ bs). apply bytes_at_app. split.
      + split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. destruct i; [|lia]. cbn. rewrite Z.add_0_r. exact Hb.
      + cbn [length Z.of_nat Pos.of_succ_nat Pos.succ]. replace (a + (n - Z.of_nat (S k)) + 1) with (a + (n - Z.of_nat k)) by lia. exact B. }
  destruct (REC (Z.to_nat n) ltac:(lia)) as (bs & L & B). exists bs. split; [exact L|].
  replace (a + (n - Z.of_nat (Z.to_nat n))) with a in B by lia. exact B.
Qed.

End WithCeiling0.
