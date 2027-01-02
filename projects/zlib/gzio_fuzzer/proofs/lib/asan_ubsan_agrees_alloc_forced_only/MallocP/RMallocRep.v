(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/MallocP/RMallocRep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 10 of its 704 lines of code are new or changed and 9 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/MallocP/RMallocRep.v of this fuzz target, with its module paths changed. *)
(* reloc-zl14g5 cc00d5677c6e5b3918d1e32b27f164f4 *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio) *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.ImgOS Require ReproOSegs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Export MallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Export F_syscalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Prog.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMallocRep () := KReplay.lz_vm "#$n~C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only6M!s9$7CeilWinAceil_window_holds!t;~;!t;-I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic2eq!s@49Datatypes4bool00!u5o4Spec!u:&;ranges_freeC:!t2m7!t,%P:R!s/%Rep<WithCeiling0<ref_reservedK!usA1C!vU73iffC!s_<andb!sD<3orbC56Stdlib6ZArith6BinInt1Z3le!sC>ad!t|-!xQ62!sD=8positive!sKI3!sKG1!yh83and00!uu,7Classes9MorphismsDiff_impl_subrelationC4!ul&4Bool!s'$=andb_true_!w50!sx5NReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4impl!sk?B!u?-_proper!sU5>!sU+_Prop@and_iff!tt+!zG=unit!zG/!tO5F!tO/!uH8!sY4@!sY1f!sS@Fr!w#,!uU$_proxy!sY?I!sY,!sc0!s\7?R!xt'!s6%=iff_!xB+!#4g8or00!yK6<or!yJ-!|Y;2le!wgD?or!wf0!ss<6leb_le!x-=list01I!t{'9micromega:ZM!s1';!s{%Proof!#78>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'!x-,!su35eKindI!{xA!t\=4kind01!t|F5!sJF6!sJF4K!ulL!te77EnvRing5PExpr!x08!sI22!t?D3Op2!spG!vEG3!{C<6option02!x:<8B!sl&!sH6!{g-CZ!sT$Checker_soun!#=22!#@A+1!srA=!sr0!sR6!{9&4fin!#<A@1I!#A2y6mstate00I45stdpp9bitvector;definitions2bv00!tp>N02I!waC!#CFo3Lib5Frame3ivl!#C<~!#C<25rmrep!t@~!t@4;rregions_wf!tF~!tF49!u`$_ctx!tD~!tD4=!tD%globals!w-~!w-6!tH$area!tF~!tF5<!uh&roup!tG~!tG<shadow!}Ty5munch!t&zwmono!t&tImage5pseg!#S7v9!wQ+6W_high!#?D<prod!#RT|:s!#Q2'!#T_=N00!#9q{!#5+$00C3!#9q$4base6lookupI!s:'gma!s'%00C!#:A%7n!ts%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%!vx{9s_!#7W%!#@=C1!#J9=t!tn{6r_base!#Jg<modulo!tM{5r_len!#Zk|ound_up_pg!~ys7!#67%=!sD%c!s4%!#Z88not!#3D~p5lr_lo!}R{4area!#4&|4aptr!}l+decid!}l$prod_!~2&!~K3Z!~K<>!s]$!~N4!~l-Z!sD-!uIz7s!#>w$!#ce9x!#\z-!#_q2fst!sC=snd!xT{5rkin!#9Y}6r_kindK!u5~nd03!{k|ghdr!v<}8s!#Cy&!#3-~?!#?L$_disjoint!#Bix=!t,'_fromI!t2sCells4cell!#PTt4Step8rw_cells!#;[<of_na!v]u!uQ$:!tJ$_size!wfyB!uV'_transport!#W{73and01!#KJ~!#KJ24RCTX!t?~!t?4?rctx_head!x`&!w7r3Arr6u64arr!~7~ep7active!#Kj~ep6usage!vBx5u8!vA~!vA$:unmap_seq!vD~Rep8bounces!t4~Rep>ctx_tail!zv&!#b,4;Zify!#m\%;rew_iff_rev!#KM;3nat!#w0-!sE71!t7B5mkrel!#G'78!tN%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!uj@0!{Ww@!~s%!#7$+!#|P<mul!#D?;6length!w79eq_ind_!#xE,5Lists7ListDef3seq!#kQD5!va+!sd%4List:!tF%_seq!t+<map!{i~ep2pw!#F&{!#6M$!up?!uT~!uT%wz!uT{5usage!{<w?u8!{;1!v@~p2b8!v@{9!#8z'!t0{7!#8t%!#@{~!#@{26RMLOCK!#~RA2K!y/r!#I#-2!#l1~!#l13RNEED_LOCKS!uK~04!uK~!uK4:RPAGE_SIZE!uJ~!#Im~!#Im48RGOT_SSP!vg~!vg6SSP_GUARD!~Co1P3Rnd8rr_guard!#3Fz4conc!#4K{a_checkC!#~E?;bv_unsigned!v`u9rr_secre!#ip|a_nex!t,|8a_nslots!u6|NSLOTS!u6|AREA_HDR!#<S{META_SIZE!#>e~p:meta!#U4t!u@/<get_!t5$re!}K|4aadd!#8A~5!wM~ep5zero!#@}~!#@}39rarea_!$0n~!$0n5:!tD%conc!#Q259SatDivModCZ_mod_nonneg!s,&K!$8O?!$B+/!$;qD5Psatz!$>#7!sO82!tLN1!$=?H5!sMI1!tqK5!sOK7!#6r{m_prev!t,~!#:1~5m_mem!#>t{m_avail!t-~fre!#?Rp!#4U39meta_wo!#C@|6g_meta!#[6;4lan!tK|<g_!#X%$_id!$<w~!$<w3:rgroup_rep!$G#9x!#K:~!#K:4;!t_&!#Gnr3Lib3Mem5wr_at!#z+z7cellva!$cN}9cell_rea!zJ|:get!$>m%K!vE~!vE$1!xQw8bytes_at!zv~!zv6!vQ%_rep!uKs!#xm$?!zx$!#`Sx!#y{,!v['!t7,".
Open Scope bv_scope.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Export Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#$EOp%1p%2p%3p%4p'2g0000p,4CE__O1g001]!s4/3DS10Q10g003bS11g004<S12g004\g006@f1f0O3g0089S13!s0%YS14Q11Q!sN$92S15g009PS16g009mS17g00:JS18f2f1O2S19g00:gS1:g00;ES1;Q!s%Og00;jS1<O1!s$9S1=!s3/>O2Q17Q18Q1>Q1:!t3M<OS1?Q!t6'S1@!t=;AO1S1BO2S1Cf2O2O2S1DQ15Q16!tG$9!tDMQ1?!s%$;!tE-EO1S1F!tJ9!sH%G!uX,G!t:L?Q1E!s{?HO1S1IO2S1J!uK%!uHX?Q!u1?O1S1K!u3,K!s}$=O1S1LO2S1M!tG=H!sc%N!sc,N!w+R@!te?O1S1OO2S1P!tQ'3O!xH&Q!s4%3g00=4S1R!{`%Q1D!s<$!s4'Q!s4$O2S1SO2g00=OS1T!sC'!uE+8f3f!s{$UQ!ze+Cf!t9$S1V!sO-UQ!xS+J!sF'W!sF1!vf'M!sF%!sC1!vF'P!sC'!sj&XO2S1Y!uH&Q!uC,V!s7$S1Z!s7'Y!s7&[O2f0O3i205lemmapB0120g00>@S1\!u|$Q!sI$2Q1SQ14Q1[!s}-W!vB0X!vB+]!vB$>aS1^p-0!s%%i211BpB1121Q14g00?\S1_!sB%!s7%@CS1`O4S1aQ1Rg00@aS1b!sf+!sa%pB1000Q!s_'!s>%!s8$4Q!st-Q14O4S1cO4S1d!st%APS1e!s_2!tZ%Q1aO4S1fg00BBS1gg00BbS1h!sP74g00CU!t3%O2S1iQ1cQ1aQ!sT'!sK%Q1i!s+$`Q1TO8O8S1jO7S1k!vH'!yD'4f!vM$l!yD/4!x?'3S1mg00DBS1n!vB+E5!s1,kO3S1oQ1mO4!zH4l!yw/!sy$S1p!sF1!yw,!sF&q!sF1!yz,!ta+2S1rO2S1s!yx5p!u%&t!s7's!s7&u!yU$;!yo%Q1\!yL$X!yj'RQ1ZQ1]O2!vN$u!sw-q!yr0r!yr+vO2Q!ym-!x4/!sd$!w'45f!wp$w!w'/5!w'-xQ!v~'Q1oQ1xO4!tT-!sk%w!vl/!sb/y!w?4w!vw/!sQ$S1z!sF1!vw,!sF&{!vz&|!s~+}!v:&y!tY-z!sB&~!s7'|!s7%20O2S21!v5<c!sj$e!ss$!u_/yO4Q1}Q21f0O;!wg0qQ1r!wg-m!s+$tQ1v!up%4Q20!tf-{!wo03!tc&2O2S23!wrS6f5O2S24!wr$S25!wu&6O2S26!v<'27!u?027!wx524!wx/6!wx,28!sQ7!wx,!sQ/9!xK324!x'/!sQ$S2:!x'$!sY&;O2S2<!vV%!t9%29!t?,!sR%3Q!v;%=O2S2!u]$?!x$B28!ug18O4Q2<Q2>!s^C9!s^19O4Q2;Q2=!x`%!xb0!zB%!xb+x!z=-~Q2!#;t%!xj$7g00F[S2@!uL'5!xo/26Q!}`&2AO2Q!#7g3i221A!s1$2S2BQ1d!z\'fQ1gQ1j!y$37!xk%C!y$&D!y$&7O2S2E!w>&Q!tZ,!#=L/2E!tZ+Ff0!xg4C!y:$S2G!y=&!sz$H!x:+I!sW7!y@,7!y@+!sN7!y=,!sN-2!#?Y$2JO2S2KQ2K!we1KO4O=!#<o'G5S2LQ25Q26!w^,2AQ2?!wN&I!um-G!um0H!um+MO!}7C!sj+!w5%8!u|%N!#6'%!~7-!w=$8!s;&O2S2O!u41O!}<6N!w$&P!w$&8O2S2!#BO&S2R!sW7KO2S2S!w'&!sW$T!sW+U!sW7!w1,8!w11S2VO2S2W!vY&!vK+P!vK0!#C`'2XQ!sR%eQ2RQ2Xf0Q2WQ2W!u]1WO4O6!|H+2LQ2GQ2H!wh-F!s+$MQ2J!|@+U!tK-S!tK0T!tK+Y!wpS9!v;%Z!wp:9!wp-[!u91[!wp%!sv/2Z!#6-%!sm1J!sm0\!wD4Z!wu&]!wu&9O2S2^!wu+_!sW7NO2S2`!wx&!sW$a!sW+b!w~&cO2S2d!vo&\!x+1]!v_0^!tl+eQ!s]%fO!#;OB2\!v-1\O4Q2dQ2f!sC$_Q2ef0Q2cQ2c!sN1c!xi%!xk0SQ2T!xk-O!s+$X!s+$YQ2V!#65,b!u:-`!u:0a!u:+g!xsS:!v`%h!xs,S2i!xv0:!s>+jO2S2k!uI1k!xy6h!xy::!xy-l!s\7K!s\5M!s\0m!x~4h!x~&n!x~&:O2S2o!u%+p!x~&qO2S2r!w&&!tJ%m!y+1n!vp0o!tA+s!sh&tO2S2uO2S2v!y4Cl!vA1lO4Q2rQ2u!s^Cm!s^1mO4Q2qQ2t!sC$pQ2sf0Q22Q22!sN12O4S2w!yo%!yq0`Q2a!yq-[!{s-e!s+$g!#9G%!yy+ig00GUS2xQ!y$&S2yO2Q1bQ!#<X7!yb2;!wD%z!yb/{!yb0;!s>+|O2Q2@Q2xQ!sV&S2}Q2|O2g00H1S2~Q2{Q2}f0Q2|Q2|!uh1|O4O6!yW4z!z5:!tC'O2!sY7!z28!sYAN!sY5P!sY/!vs'S30Q30!u1030!#=9/HbS31!w2'!wo+@Q2yQ2jO2Q2v!w_&|Q2x!v_&S32!wYA2xQ18f<!sR%3!v{%34!wN0<!wN'35!wN%34!t/&<O2S36O2S37!zm<2@Q2~Q34!uP14O4Q35Q36f0O;!vU333!wc,S38!wf0!t[,9!w6533!wi:<!wi<33!wi:<!wi3S3:O2S3;Q3;!uB1;!wl,Q31!w?&!wf/}Q!wL$3!s9$4Q38Q2x!u['S3!t7$!#7+B!wm%=!w8%=!|B%!wJ%=!tj%>!tb1>!#6h43=!vt/?!vt0=!s>+@O2S3A!sb7!vw8=!vw==!vw:=!vw5B!vJ,x!tv'S3CQ!t\%DQ!sG%eQ3AQ3D!ye$?Q3Cf0Q3@Q3@!up1@!~M$3BQ3B!s?1B!#B%/31!wH'!wp'37!tR&3<Q!ys$3:!#5A&3!wG%!vF$S3E!wwM>!sX%F!ww/>!uj%G!tl1G!ww+2xQ3F!uy&H!wl0!#6#'3IO2S3J!w94F!wl,S3K!wo0!sb,L!wr6F!wr:>!wr1S3MO2S3N!sh+3H!v7&>O2S3OO2S3PQ!sF%eQ3JQ3P!~vCH!u}1HO4Q3IQ3O!~v$3NQ3N!sG1N!x43!w\%!x3+>!th'CQ!wo$3B!x3+K!vy'KO2S3Q!x4M?!uU%R!x4/?!x4%S!tl1S!x40R!}#%!v@%!sW&T!wB4R!w{/U!w{0?!s>+VO2S3W!sb7!w~8?!w~3XO2S3Y!vB&T!tr1!v,$ZQ!t2%[Q!sR%\O!#FVB3T!ur1TO4Q3YQ3\!sC$WQ3[!xO$UQ3Zf0Q3VQ3V!sW1V!}`%XQ3X!s?1X!#Fx131!w}'!xU+G!s+$P!x['QQ!{=$3M!#@,+3V!w?$!vc$S3]!x\M@!sX%^!x\/@!x'%_!tv1_!x\0^!x\/!sW&`!sF1!w0$a!xQ0@!xQ+bO2S3c!xQ4^!xQ,S3d!xT0!sb,e!xW+fO2S3g!vD&!tM'3a!v&&@O2S3hO2S3iQ!sQ%j!xVE`!ul1`O4Q3gQ3j!sC$cQ3i!~BCa!sg1aO4Q3bQ3h!~B%fQ3f!sG1f!xn5!x6%!xm+S!{-03ZQ!xO$3X!xm-d!w;'NO2S3k!xnMA!vD%l!xn/A!x=%!#HB03m!xn0l!xn/!sW&n!sF1K!sF&M!sF'o!x]4l!x]/p!x]0A!s>+qO2S3r!x`&sO2S3t!v7&!t?$!s}+!tE&!ux$uQ!s]%v!s]&wO2S3x!xlEn!uj1nO4Q3tQ3x!s^Co!s^1oO4Q3sQ3w!sC$rQ3v!y1$pQ3uf0Q3qQ3q!sW1q!~|$!#L0$!#Kw331!xI'!y%+_!{X,3i!y/'kQ!|%+!y1-q!wK$!vo$S3y!y0MB!sX%z!y0/B!x7%{!u31{!y00z!y0/!sW&|!sF1!y0,!sF&}!sF1!x1$~!x}0B!x}'40O2S41!xF%4!s'$!#Bn%!t4%!sr+3~!uo&BO2S44O2S45!s\&6O2S47!x|E!#Mr03|O4Q43Q47!s^C}!s^1}O4Q42Q46Q1eQ41Q45!#3JB~!sg1~O4Q40Q44f0O;!y<>!xT%!y;+mQ!|353uQ!xs$!y;,!t6$!$-G%IBg00IbS48O1g00JNQ!s0'n!sG%KLQ10f2O2f1g00KjQ10O1O4g00LH!s2$g00Lfg00MJS49!s8'N5S4:g00NTS4;Q4;g00O4S4<g00OTS4=Q!sQ&Q4:Q!sG$Q!sB$P8S4>!sB;\S4?!sB:Q@S4@!t~%QkS4A!s1%RNS4B!u`$<O2S4CQ!s4&!$+m%2O3S4Dg00S1S4Eg00SXS4F!sH$>O2S4GO4Q1gO7S4HQ!tH9Q!tC$Q!t>$Q4GQ!sd&BO2O3Q4EQ4C!si&O7Q!uj9Q!ue9!t>BD!t'$!t;%GO2S4I!ty+J!tyHI!sd'I!ty~!ty4KO2S4K!ty+L!tyHK!sd'L!ty~!ty4NO2S4M!ty+N!tyHM!sd'O!ty6g00T;!sj7f4O6O7!s$%g00T_Q4;O1!uPS!zaCI!vXb!ynCK!t-b!x{CM!t-4!so:!wqC!wh%!$4z1A!$4H,4OO2!t;2!s$&8g00UA!t',<O2g00Ucf0f2g00VUQ12Q!#z]$1!$=E$Vof0f!#pT&dg00W[!#4I$X:f1O3O4i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x2!s4$7i284__p!sB%8!#82'!#<V+18f0f1O2S4P!#=x-0!#>v$!sL'4P!#=d-!sC6!#=a+!sC6N!sC&P!sC%f!#@#,!tU-1f2O2S4Q!tU,Gf1!ss2Q!tU,K!sC7!tU'N!sC&!s@,!tR&4O!s@%!#;:%B100!#<h$6!s+$7!s+$8f0Q22fBfCf1O4i297__arith!w6$9i2:1H!s1$:!s+~B012:i2;1n!s1$;i2<1b!s1$<i2=<CEIL_RANGE__!sX$=o").
Qed.

Lemma rreserved_disjoint1 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  b + n <= 0x10000 \/ 0x60000 <= b.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__). intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

Lemma rwr_in_image : forall st rid a len,
  rregions_wf st -> wr_in st rid a len ->
  ((a + len <= 0x2d000 \/ 0x2e000 <= a) /\ (a + len <= 0x2e000 \/ 0x60000 <= a)) /\ 0 <= a /\ a + len <= 2^64.
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st rid a len (_ & WR & _) (r & Hr & H1 & H2 & H3).
  destruct (WR rid r Hr) as (B0 & _ & L0 & BC & RF). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in BC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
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
Proof. try (pose proof ceil_window_holds as CEIL_RANGE__).
  intros st m g f off v MR (a & ar & k & Ha & Hk & Eg) Hv Hat Hupd Hoff.
  pose proof MR as (WF & CX & GL & AR & GR & SH).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec.Malloc.MCEIL in RBC; try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *.
  pose proof (rarea_lr_lo st a ar ra WF Ha Hra) as LRa.
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  assert (WI : wr_in st (fst a) (conc st g + Z.of_nat off) (Z.of_nat (length (le4 (wz v))))).
  { exists ra. rewrite length_le4. cbn [Z.of_nat Pos.of_succ_nat Pos.to_nat]. split; [exact Hra|]. rewrite HG, Ca. destruct Hoff; subst; cbn; lia. }
  assert (Hconc : forall q, conc (upd_meta g f st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|]. eapply rmrep_ctx_frame; eauto.
  - eapply rmrep_globals_frame; eauto.
  - intros a' ar' Ha'. cbn in Ha'.
    assert (Hpw : forall q, pw (upd_meta g f st) q = pw st q) by (intros [q|]; reflexivity).
    assert (Hmc : forall mr, meta_cells (upd_meta g f st) mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
    destruct (rarea_conc st a' ar' WF Ha') as (ra' & Hra' & Ca' & Sa0' & Sa1' & SaL' & NK' & _).
    pose proof (rarea_lr_lo st a' ar' ra' WF Ha' Hra') as LRa'.
    destruct (decide (a' = a)) as [->|NEa].
    +
      rewrite Ha in Ha'. inversion Ha'; subst ar'.
      destruct (AR a ar Ha) as (HD & SL & PD). unfold rarea_rep. rewrite !Hconc, Hpw. rewrite length_le4 in *.
      split; [|split].
      * apply rw_cells_frame; [exact HD|lia|rewrite length_le4; cbn in *; lia|]. rewrite length_le4, HG. cbn. destruct Hoff; subst; cbn; lia.
      * intros k' Hk'. rewrite Hmc, get_meta_rec_upd.
        destruct (Z.eq_dec k' k) as [->|NEk].
        -- rewrite <- Eg, aptr_eqb_refl.
           replace (conc st g + Z.of_nat off) with (conc st a + 24 + 40 * k + Z.of_nat off) by (rewrite HG; lia).
           rewrite <- Hupd. unfold le4. change (Z_to_le_bytes 4 (bv_unsigned (wz v))) with (cbytes (C4 (wz v))).
           eapply rw_cells_write; [ | apply Hat | reflexivity | exact I].
           rewrite Eg. replace (24 + 40 * k) with (AREA_HDR + META_SIZE * k) by reflexivity. apply SL. unfold NSLOTS. lia.
        -- replace (aptr_eqb (aadd a (24 + 40 * k')) g) with false.
           2:{ symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn. rewrite N.eqb_refl. cbn. apply Z.eqb_neq. lia. }
           apply rw_cells_frame; [apply SL; lia|lia|rewrite length_le4; cbn in *; lia|].
           rewrite length_le4, HG. cbn [cells_size meta_cells csize Nat.add length]. unfold AREA_HDR, META_SIZE. destruct Hoff; subst; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; nia.
      * apply rw_cells_frame; [exact PD|lia|rewrite length_le4; cbn in *; lia|]. rewrite length_le4, HG. cbn. destruct Hoff; subst; cbn; lia.
    +
      assert (PG : fst a' <> fst a \/ (fst a' = fst a /\ (snd a' + 4096 <= snd a \/ snd a + 4096 <= snd a'))).
      { destruct (N.eq_dec (fst a') (fst a)) as [E|NE]; [right|left; exact NE]. split; [exact E|].
        assert (snd a' <> snd a) by (intros E2; apply NEa; destruct a, a'; cbn in *; congruence).
        Z.div_mod_to_equations. nia. }
      eapply rarea_rep_ext; [exact Hconc| |].
      { intros k0 Hk0. rewrite get_meta_rec_upd.
        replace (aptr_eqb (aadd a' (AREA_HDR + META_SIZE * k0)) g) with false; [reflexivity|].
        symmetry. rewrite Eg. unfold aptr_eqb, aadd, AREA_HDR, META_SIZE. cbn [fst snd].
        destruct PG as [NE|[E PG]].
        - rewrite (proj2 (N.eqb_neq _ _) NE). reflexivity.
        - rewrite E, N.eqb_refl. cbn [andb]. apply Z.eqb_neq. unfold NSLOTS in *. lia. }
      apply rarea_rep_frame; [exact WF|exact Ha'|lia|rewrite length_le4; cbn in *; lia| |exact (AR a' ar' Ha')].
      rewrite length_le4, Ca', HG, Ca. cbn [Z.of_nat Pos.of_succ_nat Pos.succ Pos.to_nat].
      destruct PG as [NE|[E PG]].
      * destruct (rwr_in_other st _ _ _ _ ra' WF WI Hra' NE); rewrite ?HG, ?Ca in *; cbn in *; lia.
      * rewrite E, Hra in Hra'. inversion Hra'; subst ra'. destruct Hoff; subst; cbn; lia.
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _). pose proof (lr_lo_group rb Kb) as LRb.
    apply rgroup_rep_frame; [lia|rewrite length_le4; cbn in *; lia| |exact (GR b gh Hb)]. rewrite Cb, length_le4. cbn.
    assert (NE : fst b <> fst a) by (intros E; rewrite E, Hra in Hrb; inversion Hrb; subst; congruence).
    destruct (rwr_in_other st _ _ _ _ rb WF WI Hrb NE); cbn in *; lia.
  - intros rid r' Hr' Hk'. cbn in Hr'.
    eapply rshadow_rep_ext; [reflexivity|]. pose proof (lr_lo_group r' Hk') as LR'.
    apply rshadow_rep_frame; [lia|rewrite length_le4; cbn in *; lia| |exact (SH rid r' Hr' Hk')]. rewrite length_le4. cbn.
    assert (NE : rid <> fst a) by (intros E; subst; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (rwr_in_other st _ _ _ _ r' WF WI Hr' NE); cbn in *; lia.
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
Proof. ltac2:(KReplay.run1z (kr_t_RMallocRep ()) [] "#'cCp%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000p,4CE__O1g001]!s4/XXg00Z9S10g00Z\S11g00;ES12Q!s%1g00;jS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g00[:S1;Q10Q11Q!sP%<O1S1=O1pB1000S1>Q1>g00JNS1?g00[\!t_$]6S1@f3f2O2g00=4S1Ag00^hS1Bf4O1Q!s5$``S1Cf4f3O2!s7%bVS1Df3!sF'dPS1E!sF/fHS1F!s7%g00hAS1G!s4%!s$'g00j:S1Hf2!s>$3g00kVS1Ig00m2S1Jf5f4!s<$nNS1K!v`&f4O2Q1@f8f6O2!uM%!s+/f0Q1Bf6!tc$Q1Cf7f6!t^$Q1D!s<+E!s<-F!s2'G!s/%!s$'!se&8f7!se+7!se+!s<,F!s2'G!s/%!sc'Hf6!s7$3Q1IQ1Jf9f8O3Q!u;,8!u;%<f:!u;;Cf:f9!tJ+:!tJ+;f:!tJ+!s2&G!s/%!u/-Df;!sW+<f;!sW+!s2&G!s/%!ty':!s5$!ty'=f<!ty0<!ty%@f>!ty;Df=!t<+?f>!t<+!s2&G!s/%!tk+Ef@f?!sK+!s2&G!s/%!t_%>!s3$!t_'Af@!t_0@!t_%DfB!t_;EfBfA!t0+CfB!t0%!s/$!s=+DfC!s=%!s/&HfB!s1$!tE'EfD!tE0D!tE%HfF!tE;FfFfE!sz%GfF!sz%E!s1$!sz'HfG!sz0GO2fDQ1BfK!|T'3bS1LQ1?g0102S1Mg003DS1NQ1NO2O1S1Og010RS1PfL!}r$6@S1QO3!sd$125S1Rg012SS1SQ1LQ1;Q1SO1g0144S1TQ1RQ1Sg014HS1UQ!sR$4\S1Vg0155S1WQ1SO4S1Xg015SS1Y!sW$VQ!s?+Zf1g015lS1[fNO1O6g017NS1\Q1Sf0O2S1]!tZ'80S1^g00X:S1_g018LS1`f1O1O2S1a!wK$LQ1Ng019kS1bQ!sC%g00:gS1cQ!#5c3Q18!#5^$dO1!s$'S1eO2Q1_O3S1f!v_%GUS1gQ!t@$:KS1h!t@%!t=$gg00:JS1i!t:+1;iS1jQ!sL&1S1kO2g01=MS1l!#7X'O2S1mQ1Lg004<S1ng004\S1oQ1Q!so&Q1kO3g0089S1pO!#58'S1q!y3%i201rpB1120i213rid!s3$!|B%RQ1S!s+'!ww+Q!wr'Q1XQ1Zf3Q1[fPO1O6Q!w2%!t,$rO3!sZ>2Q1[fQ!sZ-!u@$sO3g01?3S1t!sb$Rf5f3O3!w@$F[Q1gQ!v>%5O1Q!v9%5!v9%uO2S1vg01?LS1wf3!vu%!sU'3!sU+!#:L%xO2Q1w!sc$2!|?'S1y!|B/i222r2!v%$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!vQ$M!u^$NO2S1zg01@oS1{!v#'{!v#&zQ1{Q1Ug01BNS1|g01Ck!{4'Ng01DIS1}O4S1~g01Db!{O-NQ1}g01ECO6S20Q1{O4S21Q1YQ1|Q1~Q!s:+2!{s$EaS23!{s%!w-${!{n$24!w-$GAS25!wY$S!{X'!ws8g01G[S26!uO%f3O3S27!xb-]O3S28!{+%!{C%H8S29!sU/:O2S2;!sI'iQ2:Q!|+%!w\$0!w\$2<!{q&L!u]$b!sK,_!}m$Q!y'$g01HUS2=g01J5S2>f0!|:$KTS2?O3S2@O1S2!t5%wf0O1!xq&0O1Q2!#9~'!{g$2BO2pB0120!xq'i262a!{r%6i271a!s1$7Q!x7$M4S2C!vC&2C!x7+2CQ1U!wC,2CO4S2D!wW0!s:%E!wW$NSS2F!wW,2C!wW%GO3Q!wR/!vm%2@!s+$!vV2cQ16O1S2HO2Q!vR%!vO-!s<$1_!~F'S2I!u[582gh!uP$8i291b!s1$9!#;J&@fMfKO2f0!s}$OQ1PfNO1Q!#7m%!~jD1!~6-]O3Q!#3l&!#3g$!#3`WS!st%!#3VET!sP%sO3Q!~'1!}}%!}u%!}o%!}g-!}C%!}W621Q22f1Q23!uH&24!wm2!t^<Q!|/%S!|/-JQ!z/5!z%%!y|+Q!yw:2DQ2Ef1Q2F!tW'!yF4JQ!xX5!xR%!xM1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-K!x0hR!x0:K!x0FQ1@fQfO!}U%!x6GT!x6pW!x6LX!x6|U!x6YW!x6-L!x6hU!x6:L!x6H!w>PX!w>LY!w>|V!w>YX!w>-M!w>hV!w>:M!w>DQ1@fUfS!|L/!wDGZ!wDL[!wD|Y!wDY[!wD-N!wDhY!wD:N!wDF!ubJZ!ubY\!ub-O!ubhZ!ub:O!ubBQ1@fYfW!y~%!uhG\!uhY^!uh+!ueh]!ue9!tTC_!tT-!v5BN!s%$gQ1if1!#Fv$PQ!#R&02Qg01P4!#W%&\f2f1fDf0O6pB0000i2:1n!t1$:!s+$7!s{&!s^$Qa!sW%O3!tK-:!uy'N!#W_$SES2RO1g01TbS2SQ1Jf^!t\$4S2T!tk&2g01V@S2Ug01V`S2V!#T0$O2!t|3Wg01XA!sj%`f_f3!t~$HfGf4f3Q2UQ2Vf2O1O1f0O3O:i2;2HB!u/$;i2<1H!s1$<i2=2cs!s2$=i2>1A!s1$>!u%%Q2RO1Q2TQ2WQ!t}%!t5$O4!#3f3=!s+$>g01YjS2XQ1Bf^O!#bI&^f\O2S2Y!s5$Df\!s?&E!s?'Z!s5$F!s5'[Q1G!s2'!s'$]O2S2^O2S2_O2fWQ2XQ2YQ2_!{w$!te$]g01ZES2`g01\6S2a!z^$4!#Yf$^2S2b!sL$Q1iQ2`Q!#Y;0g00<OS2!s:%!#TR$2!#Y@%S2e!s,%fO2S2gg01_MS2h!t'+Q!s~?Q!sy%2c!s/$!t#&iO1S2j!#ZF+O1S2kO2S2lg01a2S2m!u0/bVS2n!t0G!s+&!t3&oO1S2p!t3/O1S2qO2S2rg01d0S2s!u:-!t0B2cQ!ss5tO2S2ug01eXS2v!ss&!wR&!tz@j!sp3wO2S2xg01g>S2y!sp%!#S,&Q1Cf_f]O2fS!z>'Q2`Q2af`!wH1`Q2gQ2hfa!s=4lQ2m!s=-n!s=&rQ2s!s=6uQ2v!s=&!t>%`Q2xQ2y!s:%!te,!t/'a!tF&b!tF1a!tF&b!t/1a!tF&!s=5!tF$b!tF-a!tF&b!tF,Q1CfcfaO2f0!t5&c!tL&d!tL1d!tL&e!t51d!tL&!s=5!tL$e!tL-d!tL&e!tL/!t,'e!t,&f!sn1e!t,&!s=5!t,$f!t,-e!t,&f!t,'Q1Cfgfe!uQ-g!t3&h!st1h!t3&i!s=4!t3$i!t3-h!t3&i!t3,!sU'i!sl&j!sl1i!sl&j!sl-i!sl&!s:$!tw%kfi!tw%!s[$k!sr&l!sr1l!sr&m!sr-l!sr&m!sr'!sS'm!sS&n!sS-m!sS&!s:%1Cfofm!tE-o!sY&p!sY-p!sY&q!s:%X!s=,!|A$r!tp+b!s=&!yS$!s=$S2z!s@0!wB$!s@&{!tw,p!uc&!s@&|!s@0!t^$!s@&}!ta2!s=&~O2S30O2S31O2S32O2fD!tl,fAg01hjS33!#dl&!#6N<!#6Z/!s;-2dO1S34!#3k135O1S36!s2%7!sA18Q2Ug01iUS39Q!s%~!s%~!s%Yg01j4S3:!u}%;O1S3<O1S3=O1S3>!v='?O1S3@!vn3A!s71O1S3B!s95C!s95D!s95E!s93!s$SS3FO1S3GO2S3H!#A\0!y_&38Q2fO2S3I!sE1g01jSS3J!#DL,Nf0i2?1xpB012?!s9%!#j6$k8Q1g!#Dj$O1i2@1y!sJ$@!sP%S3KQ3HQ3Ig01kVS3L!sz'!s%/i!t-$!t%'!s19i!t?'0VUS3M!tJ%l<S3N!tX+l_S3OQ2PO4O2i2A1m!sb$!#C@$:S3PQ38!s%$MQ1NQ38O2Q3GQ2fg01mCS3Qg01mhS3R!tg,2UQ2U!t_:3R!so&2Uf0O1!#H3%?S3SQ3FQ2f!sD'fO2O<OB!w#/!s20!sM%!#FB03TO<p-0!ue%IBS3Ug00IbS3VO1Q1?Q3VO1g00KLS3WQ1Nf!sZ$Xg00LHS3YQ1N!sE$LfS3Zg00MJS3[!s;'N5S3\g00NTS3]Q3]g00O4S3^g00OTS3_Q!sQ&Q3\Q!sG$Q!sB$P\S3`!sB:Q@S3a!tz%SXS3b!uF$!#w67!s%U!#4o+!s%1!sA>!s%0i!{o%c!s,%d!|15eO1!s$cS3fO2g00S1S3gg00RNS3h!u{$3O2S3iO4g00BBS3jO7g00T;S3k!vi7f3O6O7S3lg00T_S3mQ3]O1Q!w>9Q!w9'QkS3n!{7$b!{='S3o!s4&!z<$3S3pQ3gQ3iO4Q3jO7O8g00UA!s},^O2S3qg00Ucf0f2!zR$nQ1pO!#o-$ng00Vof0f2O2Q1pO3dg00W[!uY$_f1O3O4S3ri2B4__ffpB212Bi2C8__varmap!s8$Ci2D5__wit!s5$Di2E4__x1!|E$Ei2F4__p!s4%F!{b%Q1AQ1gQ3ff0O2!{J%s!s7$If1!#R&/E!s+$Ff0Q1g!|v1!zD~!s%&!yWgO2S3t!u//ftO3S3ui2G7__arith!vR$GO4!#7_,UQ2V!#@N&!zD$v!#Rj2e!#tO&`Q!sC6!#AB%zQ32g01nGS3wQ1Jfofq!#A:-f=fYfXfEQ2gg01olS3x!vu$5O1S3yQ2Ug020IS3zQ1:!#Am&2!uI%{g020iS3|Q3RQ3zQ3Rg021GS3}Q3:Q3EO2S3~O2S40Q3R!ty'gQ3xQ!t#$!#6T$S4!#U93!#7v%42Q!t%&EQ42Q!#AT'3I!si+Q3EO1S43O2S44O2S45!#6g146!s[3!yI/2oO1S47O1S4!$+x$49O2S4:O2S4;!#<?1!#;s2!#;n+3KQ45Q4;Q!#;B^3P!tq$I!#:[&IO2Q44Q4:!s|93x!s|E!sJ$!sS$!sy%!sb+OQ3x!#=f%4!w4&!#<2%Q3y!s%$!sW%yO2S4<Q43Q49Q3QQ!#<$KS!wy$9!sn&49!#;h$S4=!#;m>!#;Y'Q3UQ!#;O-Q3XQ!#;;%Q3Z!#6&8lQ!#6LFQ!#6G%pg021cS4>Q!#6U+!uc$?!s4&!u%$3S4@O3!#6W1Q3qQ3r!#5Y$!#5M$!#5D$!#5<$!#54/!#4{$4;!#4{8Q3u!~R+46!~$+gQ44!~E540g022FS4AQ3EQ3!z_$BO6Q!}L$g022eS4C!wf$:!}<%3AS4Dfsg024afs!|{+O2i2H1i!tu$HS4EQ3~O4O2g026@S4F!sh&!s>'6!}j-{!#3e43O:Q2XQ2{Q31Q!#3b/!#M\&f9!#3b&l!}i-!#3P$m!#3P,4G!~H&!#30/lQ!~y=H!~y-H!~y,!#68%kO2S4I!vh$S4J!~q3K!sS&4IQ!~I%L!~IPJQ4L!~Ic4IQ4!~I'4!~I,!|/~!|/Q!s+%!#?K'kO2O3Q!{thL!{tFKe!xq-!{t8Q!{d,Q!{_16_S4Mg028?!{]/1!{X'N!{X&Q!{S,N!{S2lQ4G!{S=|Q30g029]S4O!{X-!#Ut&f5!{X'r!{R'=!#V7&2O1S4PQ!#;u,Q!#;p%CO2S4QO2S4R!{f-r!u6+!{j9S!sq'CQ4S!{j4qO2S4T!tS$CO1S4UO2S4V!{r3W!{r'TQ1cQ17O1S4XO2S4Y!{zPVQ4Y!{zdTQ4T!{z'TO2Q4UQ4X!#9nRC!sZ$!sk%XO2O<S4Z!|c~!|c^q!|c$!#9f%!w:$[!|nfY!|nFW!|n+rQ4U!|n6RQ4AQ3C!#9_%\!|y&=!|y'=!|y%;AS4]g02<a!|y8^Q4Q!|y/=Q!s9'6!tM-P!|y=}Q2~Q!|t0!#_P&f1!|t'u!|t-v!|t,_!#9F&!|^/u!|^B`!|^-`!|^4tO2S4a!vN$S4b!|V3c!|V'a!x:&d!|NPbQ4d!|NdaQ4a!{a'a!|N+!{e~!{e`t!#9J$!{Zgd!{ZFc!{Z+u!{Z<!{O8Q!{J$>C!{J8e!{J5e!{J2uQ4_!{J8fD!#gJ+f0!z-4wO2S4f!{E$AO1S4gO2S4h!yl2!z3&fQ2HO2S4i!z3PhQ4i!z3dfQ4!#^H&4fO2Q4gQ2H!#7[RA!sZ$!#_5$H!#_5B!zq~!zqBw!#7X,!w7%j!z|fi!z|E!xU,!#Uj$y!#Uj'4k!#Uj;xQ!sC6O4!s$,Q1CfrfpO2ei2I2C6!tk$Ii2J2C5!s2$J!#P3$n20010!s#$12!s/&!sF$<i2K2C4!s2$K!sR+1!sR;L2C3!s2$L!sREM2C!#7>$M!sREN2C!}G%N!sR=Q2X!$&`&2^Q1!$%u,2?cS4lg02AVS4mQ2Rg02B6S4nQ4MQ1_O1O1Q3UQ2RO1O3S4o!#sQ%!se+CSS4pQ!s`'EKS4qQ4]!s`6r!s`3FhS4s!s`+H_S4t!tB$e!s`3u!s`3J<S4v!s`%Q!s[$g02L1S4w!s`3x!$$',4w!sX+g02Mhp,4RN_!tu4y!#{?+Df]O1fO!sh&_Q4lQ!uv1`Q4pQ!uO1`Q4sQ!u$1`Q4vQ!tY-`!tY$y!#|O/!s?$a!su5a!su5a!su2a!su/Q1DfaO1f0!sC&c!sy5d!sy5d!sy2d!sy1!sM'e!s`5e!s`2e!s`,Q1Dfe!tY-g!sd5h!sd2h!sd/!sK'i!sK2i!sK'Q1Dfi!t/-k!sO2l!sO'S4z!#{\+l!x55l!vC'S4{!s<0!t~%S4|!s<0!t3%S4}Q4zO2S4~O2S50O2f@!t%%f=Q!#zh7!#lD$!#y}151Q2UQ3=O1S52O2S53!#;%75!#fj$4O1S54O2S55!#;1N53Q55!#;1b51Q5!#r+&51O2Q52Q54!#;1R=!sZ$!sk%4!#;1~!#;1Qb!uM+!s1&4!#;3$!#:{`55!#l8;!#j/1pO3S56!#;81!y3%2VQ4o!yC%7!#;4:4lQ!sC6!#ix$4{Q50f@!{K%f9!z[0!#lR$!$&0112Q35O1S58O!#l71S59!zm$9Q!#~}%5:O2S5;!zr99!zr$3O1O2S5<!zoP;Q5<!zod9Q5!#eZ&59O2Q5:!t_'!ztS!uf%!sd,!#zq$!uS'O<S5=!{-~!{-U9!{-+!wH->!{6f<!#C39!zy59!zy'r!y?%?!zy<pQ!sC6!zy&|Q4~f@!#70$f5!#6V>!s%%!$1b$!zq1@!zq$?O1S5AO2S5B!zl9@!#iz$5C!zgPBQ5C!zgd@!tL$!zg%@O2Q5AQ3y!zbS?Q3yQ4<O<S5D!zK~!zKU@O2Q4?!z;fC!z;L@!z;'u!xq%E!z;<sQ!sC6!z;&}Q4zf@!#>/$f1!z;<!$Gs1!#6H2!$9J1!z^5FQ!zV%G!zV9F!zV&H!zVPGQ5H!zVdF!tL$!zV%F!zV+!yu~!yuWF!yukH!yuLF!yu'x!x0%I!yu<vQ!sC6O4f@!#Er$!#XF/!yl4!yW%!#<t6J!yI&K!yI9J!yI&!#r7O5KQ5!#r7c5J!tL$!yI%J!yI~!yI`J!yIkL!yILJ!yI'y!x0%M!yI<wQ!sC6!#W\+i2O2G!#WF$Oi2P2G!#V~$P!#WRDQ2G!#V~$Q!sRER2G!#V~$R!#V~DS2G!#V~$S!#V~@2ZQ2]Q1|!$b:5|!$b:1`!$b:'fNf2!s}$3!#SW,g02OCS5Nfaf2O2S5O!#Ub-Q1ig02P`S5P!%3Y$2R@S5QQ19g02Rj!#UM+2S5RO2O1O1!se-Dfag02TFS5S!%4V$!sD,n!#Vg$UeS5T!$_B%1Q4oO3!s$$4Q1A!|:$!%,#%f0O2Q1^f0g02WFO!tv$U!u7&b!|`$iQ5Nfcf4O2S5Vg02XeS5WO2Q3xg02ZFf!tp$XO2g02[hS5Yfcg02]PS5Z!s0$_5S5[f4!sn$WQ5XO2S5\!#VQ$!$_N&i2T1k!zQ$T!vY'!sU$O!$8G5!$>:0S5]O2!#Z:'`RQ3Cg02aoQ3C!#3P$!#Y#'5^!#U}2aQ5Nfbf3O2S5_!w`2Q5Pf2O1Q!w@8bQ5Sf2!w;5Q5T!$bo$!w67!vs+c!vs,df5O2S5`Q!vn$5XO2Q5YfdQ5ZfdQ5[f5Q!vH3!vC0a!sm$_Q!uz$!uV%g02cRS5afcfaf4f3O4!#YY,5`!u\64!u\;dQ5Sf4!u\94!u\Df!u\,gf8O2!uY1gQ5ZfgQ5[f8!uYAd!sj&ef6O2S5b!ub/!tA3g!tA,hf9O2S5c!tD1hQ5ZfhQ5[f9!tDAe!sm&ff7O2S5d!tD,Q5afgfef8f7!vy$!tN/i!tN,jf;O2S5e!tN1jQ5ZfjQ5[f;!tNAh!sm&if:O2!tK,g02eHfjf;f:fcf9O5!$maJ!%8k&<O3Q1[fk!$r'+5f!sa'NQ5Nfkf<O2S5!vh%!%7>%9!sc,S5hO2O3S5i!#3E'Q5hO2S5j!s7'iQ5h!%8g$!%9$3!s?'!%9$&2A!sE$^Q1_!t;&O2S5k!sZ0!tS&!s^-!tj0<!#9w2S5l!vv%S5m!w#&2O!$pE'!vNS=!vN%l!vN-n!vN0lf=O2S5o!vN7=O3S5p!vN%q!vN-pO2S5r!vN-p!vN;p!un-!uE5Q5aflfjf=f<!zI%!uLK?!uL%n!uL-s!uL0n!%Mo$!uI5?O3S5t!uI%u!uI-tO2S5v!uI-t!uI;t!uI:!u1J@!u1%o!$~I'S5w!u10o!%OJ$!%Hv&!u1,@O3S5x!u1%y!u1-xO2S5z!u1-x!tp&k!u13x!%@~5Q2=Q2>!t8%!v;${O!$rY$!%Kl$fQ1!uZ-!u^$5afpfnfAf@!w{%!ujEB!uj%q!uj%\Q1Sf3!u>%|!uq0r!%QC$!uq$4!uq/CO3S5}!sY%~!uq-}O2S60!uq-}!%C}-4O1O1S61!u}3}!u}=4!u}'62!u}&!~:'4!}R$63!sq0!tv&!~:64O1Q!tH%!~:064!vk2!uu/s!%Sm$!%KH'!uu+DO3S65!uu$66!uu,65O2S67!uu,65!tY&u!ui2!s?+!ui65!ui+8!ui25!u%%9!ui35!ui4v!u]3:!yH3tfrfEfD!yH+!ug$u!%V#$!ug$7!ug/FO!y6%6!%Eq'_!sC,GO3S6<O2S6=!uq-<!xh/!$M9$6>!u}3<!u}=8!u}+?!u}28!uI%@!u}38!u}/S6A!xk,8O1Q!tK%!v41B!xi4!uP1HO3S6CO2S6D!uP-C!uP/9!uP%E!uP3C!uP=9!uP+F!uP29!te%G!uP39!{:99O1Q6!#Za3S6H!xY1xfvfIfH!xY%!uW1JO3!uo,i!s>,KO3S6I!u^/<!u^%J!u^3I!u^=<!u^&!u[2<!ts%K!u[3<!x,1L!u^,<O1Q!tH%!u^1M!x'5!u:-LO3S6N!u:/=!u:%O!u:3N!u:==!u:9=!tO%P!u:3=!wo9=O1Q!tE%!u71Q!wm/|fzfMfL!wm+!uA-NO3S6R!uA/?!uA%S!uA2!sX+OO3S6T!uN=@!uN9@!tf%U!uN3@!uN9!s=$!t^$@!t^%V!uZ5W!wi0!tw4PO3S6X!tw=A!tw9A!t'%Y!tw3A!tw9A!tw+A!tw%Z!tw5[!wQ+p+01Af~fQfP!#5v,!u+/RO3S6\!u+=D!u+9D!t8%]!u+3D!u+9D!u++D!u+%^!u+5_!v{-!tO-E!tO9E!s[%`!tO3E!tO9E!tO+!$sw$!tL4a!vP-Ep+01CfUfT!vS%!t\-G!t\9H!sk%b!t\3H!t\9H!t\+H!v,%c!t_5d!v'+!t3'I!s?%e!t33I!t39I!t3+I!ui9f!ug+Ip+01GfYfX!ug%!t@'K!sO%g!t@3L!t@9L!t@+L!t@9hO2!sq3M!sq9M!sq+M!sq7!u-&Mp+01Kf]f\!{D11`fO!s~9P!s~+P!s~8!$,8&p+01NQ5Np+01Pf`O2S6i!#Uv5_!#Uv9!s]$Q5Sf!s|$!#Uy4_O!#Uy0S6j!#U|3!sj%1!#S<%p+01RfbO2S6k!#S?+S6lQ5Y!sB$Q5Z!s-&[fb!#SH%S6mO2S6n!#SN0S6o!u[/1iQ6iQ5]O2S6pQ5^O4S6qO2faQ6iQ6jfZ!#iT+6iQ2UQ3BO1S6rO2S6s!v]2!sM+1cQ48O1S6tO2S6u!sM2!#i9?6sQ6u!#i9b6!tT$!#i9$6iO2Q6rQ6t!#w4RB!sZ$!sk%t!$-fEg02g?S6v!#6]+`O3Q1efEO3S6w!ue$_!zU$S6x!s4'!#73,a!sT$O!%lG+6yQ6vQ1`fR!{5&S6z!s^'!s;$O2Q!sp/1`fT!sP&!#iI,!sp${!vk34mQ3Vg02h0S6|g02h\S6}Q1Ng02iES6~Q1NQ3=O2Q!s<$Q!s7&;O2S70!s:1!$+w%2!s6':O2S71!{>$72O3S73g02inS74!#bS$3VO1O3S75!$}|,JnS76Q1NQ!s+%!$~0$4O2S77f2g00KjS78Q1NO1O4f1!sL05O2S79f3Q!sG+S7:O4S7;!#n6C!#n'EhQ1NQ!%AU&2S7<!s9'dO2S7=!#n>%!${P$2!sL+>!#nN%S7?!#oA+!tSW!$+-$_O2S7@g02jZS7AQ7<!t,+B!t,a!uZ-1!w4$C!tA'eO2S7D!uU%7=!t>+E!t>aig02kAS7F!tI&7<Q7CO3!t,+G!#rgOi!t{&!}S$3S7H!t{$!wB'O8!s$%!#rp@i2U4__x!#[~$Ui2V4__x!#pq$Vi2W4__x!#qS$Wi2X4__x!#qm$XQ!#4J2gQ1if2f4!$}\%7I!#<6$f3O2S7J!sF&!#S4$f6O2S7K!#:O$f3!s?$f6!u:%!#JL%f4!uL$f5!}~1!s+2!#t[&U!s+$V!s+$W!s+$Xf0!#;/%TO!#[2/cO3S7M!#30'!#4p,!#9[$SfcO2f3f8fDfLO9S7N!#u\$i2Y6__sat2!s6$Yi2Z!s6%3!s6$Z!#u|'!#8s$2VQ6j!#<Q6!$&v%6oQ6qQ1NQ5UfcQ6lQ6nfX!#t%$!$U\/1iQ6k!v%$Q!$}&$2eO1S7Of1O2O2S7PQ2UQ3DO1S7QO2S7R!#:077PQ7OO2S7S!#:$N7RQ7S!#:$b7!s%$!#9;$7PO2Q7QQ7O!#:$RD!sZ$!sk%O!#:$EQ!#9{-b!#9{$GO3!#8{/7M!#8w/!#9`%!#96&!#9]+T!#9]6V!#9]7!#|G%!s%24mQ3VQ6|Q!#9V&kh!s-%lQ!uG'!#91&>O2O3Q73O3Q!#8|0!$#4'!#8t-77f2!#8S%6O2!#8g$:O4!#8EC!%7f7Q!%3v98O6!#4;@7>Q7A!$<X+!$2V'4!$I['S7TO2!#4D&7!#7Xe7C!#9|&oO2S7U!#7M%!#8e&!t0`7@Q7AQ7C!srg!t|&=Q!#9@'U!s}hiQ!#98+CQ7=!#98'!$]pT7HQ!%%9-!#3,$VQ7>O!zC$V!vy2!#9K&!$,?GU!#9=$!#95$!#9,$i2[4__x!$\V$[!s+$F!|D91Af6Q1^f1Q!yT$!#4y%f4f6O2!&CT$^Q1_f5!s@+7!#9R$8O!&&6%f4!s<$f8!|b$!#6P,f5!#6O'7O!&B<$!un$f7!#9c?!#9iC!s+$[!s+$!%9]&_!#CJ$W!#:&%V!#:&0eO3!#3R'!#4o+f4!#:%%UfeO2f3f5f:fFfNO<!#:$$!#9v$!#9l2lQ7Q!#9b3!sC,!$1/%!#Na0Rg02m:Q6m!#Nd0!sE/nY!sE?308!sE4!$,8$31V!s@%1!s@436!s@4!$]U$34!sZ-!$&{'!s$-!#<=6!uY36n!#<d9i2\2Hk!z0$\!s+$TfaQ6pQ5^fU!#OI,p!$r<$7X!#OA8p!$r9$7!${aO7XQ7!${ac6pQ6p!#NL&p!$r9LQ6wQ6yQ6zQ!#Lr4!#KI+Q!#JLD!#IAD!#H\D!#GfD!#G%Q!#G/05]!$sW/!#G1Q!#4b:!vT4IQ7JQ7KQ!#F'&!#F-$!$34$X!#F3^Q!#ED&!~B9p!{J&5^!{J:O4O4!#[b%Pp+01Nf`f_O4ei2]3RBC!uE$]i2^4RBAL!s4$^!$;MD_3RB!s3%_!sSE`2NK!s2$`!sREa3Sa!tT%a!$<ODb3Sa!$<P$b!sSEc3Sa!s3%c!sSEd2Ca!s2$d!sREe3Hr!sS%e!sSEf2!sR&f!sR712?000i2g1e!xV$gi2h2A!#N8$hi2i2A!#NR$i!t7Ej2A!v9%j!sR'1!sR62120i2k2H!tc%!#5a$!#<w$7Q2ZeQ2XQ2[Q2\Q1|!%yk5|!%yk1`!%yk'fJ!$@,'25Q1=!s%$!$;O,_!$;#0g036=S7Z!$;+2qf0!#8F-S7[!$8J$LQ1Ng037\S7\Q5QQ1<!$?=$cQ3cO1S7]O2S7^g038:S7_!s|$3O2i2l2w8!uT$l!$1S%!tg1bQ5!#;W/fcQ7Z!&J^$O1Q!tK/Q7^Q7_!sA$3!$0/%lg039_S7`!$;R/!t,/dQ5b!t,0eQ7Z!&K>%!t,85!t,%!sh,eQ5d!sh0fQ7Zf6!vS3!#;s2!s|+!vK'1O2Q7]O2Q7_!sd$3Q7`!$9^/!$;$&5c!t=0hQ7Z!#}9$!t=/3!t=C4!t=-9O1O3g03;V!wD3iQ5g!t<0kQ7Zf;!v==;!wD/f5!$o2+hQ5e!sp0jQ7Zf:!u-35!u-C5!u--:!u-&<0!$;X;!$:{$!$:K$!&H|$!$:F1!&Ht,!#la,!s?'!#sr&5kQ5lO2S7aO!$$P,!u\$!$9J2!$8m$!$8=$!t@&!$880!t@:p!t@-!t57!vf&jQ5o!vf0lQ7Z!#}z$!vf/7!vf3!$8l'!$87$!$7b$!tn&!$7]0!tn:t!tn<!sj$w!s+$y!s+${!s+$!$6P0!sc%!$6P5!w-01a!$6,1!ul&nQ5NfpfA!$I_&!ur&pQ7Z!#|2$!ur/;!ur6!$6#$!$5R$6!tR$!$5M1!tU$!$5A6!tn063Q!$400!s;$6!s+$8!s+$!$3T0!sc%!$3T5!s|19Q!$2O-!uj&rQ5NftfE!uj2tQ7Z!#zw$!uj/?!uj6!$2[$6?!s+$!$2I0!ud%!$2=5!tf1@Q!$1%-!s9$F!s+$!$0m0!st%!$0a5!st1GQ!$/P+!uZ&vQ5NfxfI!uZ2xQ7Z!#zL$!uZ/C!{:7!#{9&;!#{9%!tg'_Q6I!t_&!tu%I!tu&!$/x5!tu1KQ!$-g+!st-N!st0!%2t$Q!$-Z6!st1PQ!$,L&!ui&zQ5Nf|fM!ui2|Q7ZfL!ui3G!ui7!t^%R!t^0T!t^&V!t^3T!t^2UQ!$+P&!sd-X!sd&Z!sd3X!sd2YQ!$'=$!uB&~!#Ra%AfQ!uE1!s;$Q7ZfP!uH3K!uH:iQ6\!t;&jQ1hfC!#]$$b!t`2!#TC'SO3!tj2]Q!$&{$!sV9T!sV4`Q6a!u@'p+01C!uC&EfU!uC5EQ7Z!#bA$!uC/O!zP9!tI2V!tI4bQ6d!tw%6eQ6f!tR,G!tR&IfY!tR5IQ7ZfX!tR3S!~X7gQ6hf]!ss&Lf\O2S7c!sv3LQ7Zf[!sv3V!sv1S7dfR!#T#+7cQ2UQ3@O1S7eO2S7f!#i@8c!#bB&!$Dr$7gO2S7h!#T<OfQ7h!#iMccQ7c!#h`&cO2Q7eQ7g!#iMR@!sZ$!sk%g!#iMR\!xl$!$PV$!$=c$HO!#i,'!y<-]!y<&!#i_'!uk2!#hm0!#hX&<O2S7iQ72!#hYI!#yr$f2Q77O4S7j!#zC13O2S7kf5Q79O4!#hqE!#e+G!#g&%iO2S7l!#UI1!#f6fUQ!%B{&7l!#f6s=Q7U!#f6X!#X<&!yI$!#X76!#X5k!}&$f4!yU$!#e@$LQ1Nf2!#e_$5!#e/+f3!t\$f4!#XH9!#wOFO!#dK0^O3!$47'!{m-!#4$$Nf^O2f2f;fGO8!#Y%$i2m!#w7$9!s6$m!#Y,'!#3`$2VQ7d!#Y,9!#5}+J!~7$dO4e!v2$]!s+$!#XrC!s+$!#XkEn3Sb!#X?$n!sSEo3Sb!#U+$o!#UXDp3Sb!s3%p!sSEq2Cb!s2$q!sREr3Hr!sS%r!sSEs2!sR&s!#X?<!#X:$f0!$q}$t3H!#TS%ti2u1R!s1$u!w6Hl!t2B0i2v2H!t^%v!s+$!t7%9Q2[e!yz$!&drC`!&R?+5{fJ!&OK%0O4Q1Ag03=hS7m!#X2$1`f2!$;a'!$km$4!|X'!#Co%!$%L$n!#o9$61!#?7$Lg03?BS7og03@dS7pg03BFS7q!$hc$!'4i$3CiS7rf1!#6{$Ag03EKS7sQ!$gs&1`f6O1f3!#=o$1=Q4]!t\$3UQ1=O1S7tO3S7!%Dc%!tZ%!tK$^f2Q1cQ1dO1S7vO2O2S7w!}w1i2w1v!}^$wi2x1o!s1$x!#?H$!ur%bQ!&|U&x!ui/!u_'1u!u_&Q7oQ7pQ7q!$io$!tP$!uK-Q!uF%!$lH$`f7!uF&!u+$!tc3!t^%!tY%g03FhS7xfdfbf5f4O4f0!th&dQ!$X`&u!th76>!th4if:!th<!#sB$`f:!thKfDf8f7f6!#JX%!$DB&7O!#Oq2!$YY%1!$Ja/!#=\$h!sU-g!v9,!y~&7!#A8$y!#5$2!t%$nQ!'+9'7O1Q7yO3Q!'+4-Q!#NE$1AQ6A!t@08!t@'6B!so3!$Y4%!so/Q7xfifgf:f9!$Fz0:!u^7;!u^<;!u^4;!u^+;!u^%z!u^C;O1Q7z!tm11AQ6L!t80<!uV+M!sg3!$V]%!sg,Q7xfmfkf>f=!$GH3>!uB<?!uB4?O1Q!$TQ$!u6?!sL&!tM-!s|/@!u-+W!s_3@O1Q6V!s_+Q7xfqfofBfA!#O>,1hfB!tg4CO1Q!#Ly$!tg?!sL&!t-+1AQ6_!sK3DO1Q6^!sK&Q7xfufsfFfE!#NG,1`fF!xD+F!#<{6!s{3G!sU+GO!}G&pO3Q2X!~B&vQ!$Ou%6c!#4+7!sa$J!t8%O2S7{!~N0{fL!~N2S7|Q!~Q+z!u&&L!~Q%S7}!#4>GH`Q1Jfw!tj/fBf^O!&c8&7{Q7|fE!#9D/!t@&{Q!t2/!s>,|!tX&MO1f4!#85-3O1Q7tO3!#8&-!$%R$f3Q!#7z$!sl5NO1f5!sl/4!sl07WQ1^f4!se&O2f0!sf&~!sf&OO1f6!sf/5!tT66!tT%6!tT'2X!sl%p+01@!so&QO1f8O2S7~!sr,7!sr&S80!su/7!su%7!su&g03JF!tb$p+01A!s{%7~Q80f1fhfTQ7~Q!%r3'80O2O1S8!%?d,7~Q5:O2S82!#Pt8~!%Ij,83!#PlN82Q83!#Plc~Q7~!#P#&~O!%N4/!%M<C!$:#%QO!$:#2Q!u4$!$:#1SO!$:#F!#P217i!s/'0Q!$Kp$!#P2Ajf1Q7k!$9Qr6!$9QH!$63'!#O|g3iQ!$9#v!%<1'!$%5W7>O3Q!%QS&!$6k1!#OtW!$6S4Af4Q1^f1!'RI$!|7%f1f4!$6L/!s@+Q1if3!'R3$!|W'!$%M;!#P'<!$5]+:O!#`N&SO1!{[1f:!{-&f8f<fH!#Ov+y!#Ov$1!s6$y!#Ov+~Q8!#9o3eO3O9f0O4i2z2H!#JN$zi2{2Bt!s2${!#KZ11!#|H17i2|2Hc!sR$|i2}2Ho!s2$}!s+$w!s+$xO4Q7x!$q<+ei2~2_!&ri$~i302!$'$$30!#P'C312L!s2$31!sRE23!$'s%32!sSE32!$'r$33!#OU>2127!sX$;i343HWr!sY$4!sY=i352r!s_$3!$Of$\i362H!s^%!$#j$!tQ%1Q2\!%C/-372T!zn$37Q1@f]f[O2ei381D!s;$8i392WG!sm$9i3:2WA!s2$:!tY'1!#Qc:3;2DJ!sR$;!sRE<2WR!sR$<!sRE=4Hres!sT$=!vbB<i3>2H!}#$3>i3?2WM!s2$?i3@2M!}K$3@i3A2S!y;$3Ai3B2G!tX%B!x:EC2A!sR%C!sRED2G!y:%D!sREE2CX!sR$E!sREF2WF!sR$F!sREG1!v%%Gi3H2m'!s2$!|+%Ai3I2s!}@$3Ii3J<CEIL_RANGE__!xw$Jo").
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
