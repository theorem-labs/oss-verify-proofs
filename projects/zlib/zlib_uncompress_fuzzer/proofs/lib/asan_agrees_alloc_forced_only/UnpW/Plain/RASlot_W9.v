(* reloc-zl14c *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A MallocKit_AB MallocKit_A2 MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocNat MallocFacts_AS ASlot_W0 ASlot_W1 ASlot_I ASlot_W2 ASlot_W3 ASlot_W4 ASlot_W5 ASlot_W6 ASlot_W7 ASlot_W8 ASlot_W9 F_ntf_C.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2 RMallocKit_B3 RF_mm_syscalls RMallocKit_A RMallocKit_A2 RMalloc_fp RF_enframe RF_malloc_entry RF_malloc_small RF_ntf_A RF_ntf_C RAllocSlot_iface RASlot_I RMallocKit_A3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.Plain Require Import RASlot_W2 RASlot_W4 RASlot_W3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RASlot_W9 () := KReplay.lz_vm "#%+QI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t4~c4aptrI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00!wyt!vf&8ASlot_W06ta_rel!tX45Logic2eq!x?~!x?$optr!t0~oc6activeK!wRC1!w2~!w2$93gmf!vm~lloc7m_freed!t3~oc<get_me!yP$c!x&~oc6m_nextC!zZ73not!xCD2C:!tmsUnpW5Plain:R!tt%Rep5rmrep!v&t3Lib3Mem7mem_inv!uD~n4PImg5psegs!u>x4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!#7F=Z03!#6yF1!u9x5Frame3stk!wO~n;!ym&Tree<rpres_exceptC;!tC}9R!#4T&7CANSEC16rta_f!{:u!#5l28gmf_geom!#9x73and!#62u!tS&9!}w+9meta_slot!zX<2le!zW@1!#8$~c7m_avail!tm>!u1=3pow!u2@2!w${>!s,%Facts_AS5mw_ok!vG~oc5m_mem!t1~oc:m_last_idx!t6~oc;m_sizeclass!uG~!uG$freeable!#Ct~c4conc!#6:~!#6:-6rimplT!#4o~ot_W16ta_act!#9hw6MState2MSC!#LE?7Z_to_bv!#6#~!#6#$2wz!t3{=F_m!sB&ree3sx!uEvCommon8PropExec7seg_rom!zR~n<!zR&Kit_BAr!#9_'_bound!#BKx8RunConst4ATOP!#OB8or00!#9$;6modulo!#9d<ge!#>X~!#?p$gmf_grp!#QQ9x!#R}u!#4[/ghdr00C3!}/%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#WZ=N00!~;'7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!#8k~c8s_group!#;1~oc6g_meta!t2~oc<g_!#Vs$_idx!zb~oc7cellval!#VU~loc9cell_rea!#VW~oc:get_shadowC!#U0:3fst!sC=sndK!w6~!w6,2!#W:75proj2!#5o~ot_W09tr!|9&K!#5q:1!tS~!tS%8tr_g!|Y$!tR76eq_ind!sB87f_equal!sC88!s_%_r!#9U~ot_W96gmf_mw!#5&~c8m_maplen!#@Xz7RunDraw:atop_range!y&:q01!#Dr@;bv_unsigned!#>6;>pow_pos_nonneg!#=174True!#?B=:pow!sf&!#`O;!#iv$2I4!sj&9micromega:ZM!s1';!t#%!vm$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol01!wDB!t876VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!u|C7!sQ'0C!su;5eKind!#q:<uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL1!xl>5PExpr!{lF3Op2!tg8!sp2!y`>!vb$1!t8I1!wp<8B!uN&!sH6!|7-CZ!sT$Checker_sou!xM?bool!#x[-!sF81!t@A=!t@0C!{=<4f!#;T:6eq_sym!#V=~<!#7}&_lit!x<E3!wtI5!spE7!wC=prod!#F4~loc1M!#d?<eqb!sC<4lan!#Fg~oc9mask_upto!t5~oc@group!#KR,!#O?&!#uu%;from_!s2%!#Gz;2idK!x4A1!#h%=N01!t$<4negb!#B]~c8optr_eq!t4~loc:set!w'&!t6~ocDset_!xA4!{I<su!{I=3lt!v2~loc9span_loo!#V2~oc4UNIT!u\=mul!xh~oc:size_!#kfx!#Ku1!#h5$vz!uc<9mod_smal!#s%<4one!#|h<9land_!sI$!#d<}!#y_'48rt1_reg!t`=6eqb_eq!#3%~c8a!#3%z!t/&;!s,%Kit_B;!t;'_eq!ul?!#ah04Init6Specif7sum!#@F$!#?379False_in!#O$<9bits_inj'!#A0A2!si<7testbit!{Z~!{Z$07tr_bits!#[7<orb!#BS'4Bool!s'$:orb_true_r!sD68orb_pro!$$j~!$$j$9gmf_a!u8$!t9~!t9,f!vK@4and!#A+=pred!#CYD4!#U,<ones_equiv!{B=ltb_!$$7=C!yp&_!sr$!#Uz$!#4_Aspec!t>=!{S$!$@'85!|:$!#Iw3!#Wj-1!#mw~c4meta!#G&~loc5guar!#FK~oc6ta_fin!t2~oc=decay_bounce!#m7~oc8upd!#m9~!#m9$;m_set!$1I%!t7~!t7'!$C\$!|5;5ldiff!#jXx5STree5stree02!|_~oc2ev00K!t0~!t0$6!t0~oc<undef_reason01!$>g~!$>g0implT_!tL$!y><8land_0_l!#>8~ot_W0;rec!zw$gai!#<&~!$?%+sc48!#_iE7!wX~!wX0?!wX&from_ev!$2~x4Exec8evt_monoI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_!$Z`z!$Gb,mkR!$NQ~!$NQ,:RSSP_GUARD!t@~!t@/4RCTX!t:~!t:/6RMLOCK!wq~5munch!t/~5wmono!#Qb~!#Qb'3>ract_span_walk!$d8~c6!$%8$!$K||!#6c'=tr_!$&Q,!t=~!t=$<!$ab$_tran!#M#~!t<%>!t<&!#9;~loc<!s,%Kit_A3<land31!#|v$C<!zX~!zX'!$Su'5PHASE:ravz_block!#~E8or0!$,v~!$,v$>!#b}%!wA{!~b,B!$[V&!yk%por!#W;~!w8%=disjoint_high!#Q1<of_na!#=Mx5Cells:!up%size!$EV~!$EV/=r!#hO$!$ER%!#Af&5Lists4List2In!x_~Fstk!xZ,_!wQ'!#Bs~!#Bs-B!$_6-!#4w%!wA~!wA0I!tJ0of_munch_cov!~I83and01!$a&~!$a&4:!$a&$_gr!#_B~!#aR+conc!t7{!#f6/ivs_covered!#?W~!#?W2next_walk!vl~!vl%A!#;t,!$uG7!#96+1!#P,<eqb_ref!#P,{!$VE+A!#9Y,!t~'!#Nz3!$5,75!sOK7!#d;D5!|m~!|m>ct!#xE<7eqb_neq!#G>~!#G>3kip!ze$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition rta_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  lo <= a < sp
  \/ RCTX <= a < RCTX + 928
  \/ (exists q, meta_slot st q /\ conc st q <= a < conc st q + 40)
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9).

Lemma rta_fp_stack st lo sp a : lo <= a < sp -> rta_fp st lo sp a. Proof. intros; left; assumption. Qed.
Lemma rta_fp_ctx st lo sp a : RCTX <= a < RCTX + 928 -> rta_fp st lo sp a. Proof. intros; right; left; assumption. Qed.
Lemma rta_fp_meta st lo sp a q : meta_slot st q -> conc st q <= a < conc st q + 40 -> rta_fp st lo sp a.
Proof. intros; do 2 right; left. exists q; auto. Qed.
Lemma rta_fp_grp st lo sp a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 9 -> rta_fp st lo sp a.
Proof. intros; do 3 right. exists b, gh; auto. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section PHASE.
Context {R : Type}.
Variables (K : mstate -> Z -> Malloc.M R) (bail : Malloc.M R).
Variables (o : mem) (s : PState) (Q : R -> PState -> machine_state -> Prop).
Variables (st : mstate) (m : mem) (sc lo : Z).
(* [comment removed for export] *)
Variables (ra sp gp tp t2 s0 s1 a1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32).
Hypothesis TAF : taf st sc.
Hypothesis SC : 0 <= sc < 48.
Hypothesis CLO : ATOP <= lo.
Hypothesis LO : lo <= bv_unsigned sp - 144.
Let spv := bv_unsigned sp.
Let RR (t0 t1 a0 a1' a2 a3 a4 a5 a6 a7 : word) :=
  rt1_regs sc ra (Z_to_bv 64 (spv + -144)) gp tp t0 t1 t2 s1 a0 a1' a2 a3 a4 a5 a6 a7 a1 s3 s8 s9 s10 s11 t3 t4 t5 t6.
Let FRM (junk : list byte) := rta_frame junk s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.

(* [comment removed for export] *)
Hypothesis HK1 : forall stX g3 msk k m' (t0' t1' a1' a2' a3' a4' a5' a6' a7' : word),
  ta_rel sc st stX -> active stX sc = Some g3 -> gmf st sc g3 ->
  msk = m_avail (get_meta_rec stX g3) -> 0 < msk < 2^32 -> lowbit msk = 2 ^ k -> 0 <= k < 32 ->
  rmrep (upd_meta g3 (m_set_avail (msk - lowbit msk)) stX) m' -> mem_inv psegs m' -> stk psegs m' lo spv ->
  rpres_except (rta_fp st lo spv) m m' ->
  rimplT o (K (upd_meta g3 (m_set_avail (msk - lowbit msk)) stX) (lowbit msk)) s Q
    (MS (mkR ra sp gp tp t0' t1' t2 s0 s1 (wz k) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (ret_pc ra) fc None m' (seg_rom psegs)).

Lemma rfin_block : forall stX g3 msk mZ (t0 t1 a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stX -> active stX sc = Some g3 -> gmf st sc g3 ->
  msk = m_avail (get_meta_rec stX g3) -> 0 < msk < 2^32 ->
  rmrep stX mZ -> mem_inv psegs mZ -> rw_cells psegs mZ (spv + -144) (FRM junk) -> stk psegs mZ lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mZ ->
  rimplT o (ta_fin stX g3 msk K) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g3)) (wz (sxv msk)) a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 0x1a2e8) fc None mZ (seg_rom psegs)).
Proof.
  intros until junk. intros TR HA GM HM MR0 MRZ MIZ FRZ STZ PEZ.
  destruct (gmf_geom st stX sc g3 TR GM) as (MSZ & RAZ & RFZ & MWZ & EM & ELI & ESC & EFB & ECONC).
  pose proof (rmeta_slot_bounds st m g3) as GB0.
  pose proof (rmeta_slot_bounds stX mZ g3 MRZ MSZ) as (Gpos & GC & GI & _ & _).
  destruct (lowbit_facts msk ltac:(lia)) as (k & Hk & LB).
  unfold ta_fin. riprefixT. unfold RR, rt1_regs.
  eapply evt_mono.
  { eapply (rfin_walk stX mZ g3 msk lo MRZ MSZ ltac:(lia) CLO); [| exact FRZ| exact STZ| unfold spv; lia| exact MIZ].
    rewrite unsigned_lit by lia. symmetry; exact ECONC. }
  cbv beta. intros ms' (a1' & a2' & a3' & m' & k' & Hk' & LB' & -> & MU & WM & MI' & ST' & MR').
  assert (k' = k) by (rewrite LB in LB'; apply Z.pow_inj_r in LB'; lia). subst k'.
  eapply (HK1 stX g3 msk k m'); try eassumption; try lia.
  eapply rpres_except_trans; [exact PEZ|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
  cbn [ivs_covered]. split; [|split; [|exact I]].
  - intros x Hx. apply rta_fp_stack. unfold spv in *; lia.
  - intros x Hx. eapply rta_fp_meta; [exact (gmf_slot _ _ _ GM)|]. rewrite <- ECONC. lia.
Qed.

Lemma ravz_block : forall (pc : Z) stZ g3 mZ (t0 t1 a1' a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  (pc = 0x1a264 \/ pc = 0x1a270) ->
  ta_rel sc st stZ -> active stZ sc = Some g3 -> gmf st sc g3 ->
  rmrep stZ mZ -> mem_inv psegs mZ -> rw_cells psegs mZ (spv + -144) (FRM junk) -> stk psegs mZ lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mZ ->
  rimplT o (ta_avz K bail stZ g3) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g3)) a1' a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 pc) fc None mZ (seg_rom psegs)).
Proof.
  intros until junk. intros PC TR HA GM MRZ MIZ FRZ STZ PEZ.
  destruct (gmf_geom st stZ sc g3 TR GM) as (MSZ & RAZ & RFZ & MWZ & EM & ELI & ESC & EFB & ECONC).
  pose proof (rmeta_slot_bounds stZ mZ g3 MRZ MSZ) as (Gpos & GC & GI & _ & _).
  destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & Hgh & GMg & AIR & SC0 & UNK).
  destruct (proj2 (tr_groups _ _ _ TR b) (ex_intro _ gh Hgh)) as [gh1 Hgh1].
  destruct (tr_gmeta _ _ _ TR b gh1 Hgh1) as (gh' & Hgh' & GM1 & AI1). rewrite Hgh in Hgh'. inversion Hgh'; subst gh'.
  pose proof (gmf_mw _ _ _ GM) as (LI0 & _ & _ & _).
  assert (AI1R : 0 <= g_active_idx gh1 <= 31) by (destruct AI1 as [?|[? ?]]; lia).
  unfold ta_avz, activate_group.
  destruct (m_avail (get_meta_rec stZ g3) =? 0) eqn:AV0; [|unfold guard; apply rimplT_undef].
  apply Z.eqb_eq in AV0. unfold guard at 1. cbv beta.
  rewrite EM, Hmem. cbn [default].
  replace (group_active_idx stZ b) with (g_active_idx gh1).
  2:{ unfold group_active_idx, get_group. rewrite Hgh1. change 31 with (Z.ones 5). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. reflexivity. }
  set (act := mask_upto (g_active_idx gh1)). set (f := m_freed (get_meta_rec stZ g3)).
  destruct (Z.land f act =? 0) eqn:MZ; unfold guard; cbn [negb]; [apply rimplT_undef|].
  apply Z.eqb_neq in MZ.
  rewrite get_meta_rec_upd_same. cbn [m_sizeclass m_set_avail m_set_freed].
  assert (EMb : m_mem (get_meta_rec stZ g3) = Some b) by (rewrite EM; exact Hmem).
  assert (HG : bv_unsigned (Z_to_bv 64 (conc st g3)) = conc stZ g3) by (rewrite unsigned_lit by lia; symmetry; exact ECONC).
  (* [comment removed for export] *)
  unfold RR.
  eapply (rimplT_evt o _ _ _ (fun ms' => exists a1x : word, ms' = MS (rt1_regs sc ra (Z_to_bv 64 (spv + -144)) gp tp t0 t1 t2 s1 (Z_to_bv 64 (conc st g3)) a1x a2 a3 a4 a5 a6 a7 a1 s3 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1a270) fc None mZ (seg_rom psegs))).
  { destruct PC as [-> | ->].
    - eapply evt_mono. { eapply (ravz_pre_walk stZ mZ g3 sc MRZ MSZ AV0); [exact HG| exact MIZ]. } cbv beta. intros ms' ->. eexists. reflexivity.
    - apply evt_done. eexists. reflexivity. }
  intros ms0 [a1x ->].
  riprefixT. eapply evt_mono.
  { eapply (ravz_walk stZ mZ g3 b gh1 sc MRZ MSZ AV0 EMb Hgh1 AI1R RFZ MWZ MZ); [| exact SC| exact HG| exact MIZ].
    intros i. pose proof (taf_bnc _ _ TAF i) as B0. pose proof (tr_bounces _ _ _ TR i ltac:(lia)). lia. }
  cbv beta. intros ms' (a2' & a3' & a4' & a5' & a6' & a7' & m5 & -> & MU & WM & MI5 & MR5).
  set (st4 := upd_meta g3 (fun r : meta => m_set_avail (Z.land f act) (m_set_freed (Z.ldiff f act) r)) stZ) in *.
  set (st5 := decay_bounces (m_sizeclass (get_meta_rec stZ g3)) st4) in *.
  assert (TR4 : ta_rel sc st st4).
  { eapply ta_rel_trans; [exact TR|]. unfold st4. rewrite upd_meta_put. apply ta_rel_put_meta.
    - repeat split; reflexivity.
    - cbn [m_avail m_freed m_set_avail m_set_freed]. intros i Hi Hb. fold f.
      apply orb_prop in Hb. rewrite AV0, Z.bits_0. cbn [orb].
      destruct Hb as [Hb|Hb]; [rewrite Z.land_spec in Hb| rewrite Z.ldiff_spec in Hb]; apply andb_prop in Hb; destruct Hb as [Hb _]; exact Hb.
    - cbn [m_avail m_freed m_set_avail m_set_freed]. fold f. intros _ Hf.
      pose proof (land_upper f act ltac:(lia) ltac:(unfold act, mask_upto; pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh1 + 1)); lia)).
      pose proof (ldiff_le f act ltac:(lia) ltac:(unfold act, mask_upto; pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh1 + 1)); lia)).
      pose proof (Z.ldiff_nonneg f act). lia. }
  assert (TR5 : ta_rel sc st st5).
  { eapply ta_rel_trans; [exact TR4|]. unfold st5. apply ta_rel_decay.
    pose proof (taf_bnc _ _ TAF (m_sizeclass (get_meta_rec stZ g3) - 7)). pose proof (tr_bounces _ _ _ TR4 (m_sizeclass (get_meta_rec stZ g3) - 7) ltac:(lia)). lia. }
  assert (FR5 : rw_cells psegs m5 (spv + -144) (FRM junk)).
  { eapply rw_cells_transport; [exact FRZ| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
    intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia. }
  assert (ST5 : stk psegs m5 lo (spv + -144)).
  { eapply stk_transport_disjoint; [exact STZ| exact MU| exact WM|]. apply disjoint_high; [|lia].
    intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia. }
  eapply (rfin_block st5 g3 (Z.land f act) m5 t0 t1 a2' a3' a4' a5' a6' a7' junk);
    [exact TR5| | exact GM| | | exact MR5| exact MI5| exact FR5| exact ST5|].
  - unfold st5. rewrite active_decay. unfold st4. rewrite active_upd_meta. exact HA.
  - unfold st5. rewrite rec_decay. unfold st4. rewrite get_meta_rec_upd_same. reflexivity.
  - pose proof (land_upper f act ltac:(lia) ltac:(unfold act, mask_upto; pose proof (Z.pow_pos_nonneg 2 (g_active_idx gh1 + 1)); lia)). lia.
  - eapply rpres_except_trans; [exact PEZ|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
    cbn [ivs_covered]. split; [|split; [|exact I]].
    + intros x Hx. eapply rta_fp_meta; [exact (gmf_slot _ _ _ GM)|]. rewrite <- ECONC. lia.
    + intros x Hx. apply rta_fp_ctx. unfold RCTX in *. atop_facts. lia.
Qed.

Lemma ract_block : forall stY g2 msk mY (t0 t1 a1' a2 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stY -> active stY sc = Some g2 -> gmf st sc g2 ->
  msk = m_freed (get_meta_rec stY g2) ->
  (forall mn, m_next (get_meta_rec stY g2) = Some mn -> gmf st sc mn) ->
  m_next (get_meta_rec stY g2) <> None ->
  rmrep stY mY -> mem_inv psegs mY -> rw_cells psegs mY (spv + -144) (FRM junk) -> stk psegs mY lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mY ->
  rimplT o (ta_act sc K bail stY g2 msk) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g2)) a1' a2 (wz (sxv msk)) (Z_to_bv 64 2) a5 a6 a7) F (Z_to_bv 64 0x1a23c) fc None mY (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RASlot_W9 ()) [] "#33{p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001VS11g0038S12g003VS13g0049S14g004WS15Q!s%1g005<S16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g005aS1>Q13Q14Q18!s\%?O1pB1!tU$@Q1=!s%5g006CS1AQ1?O1g006cS1Bp,2scp,2stf;O3g008MS1Cg008gS1Dg00:IS1Ef<!sN$O2g00;mS1FQ11f;O2S1G!s[$<OS1H!sl$!sN$f<O3Q1CQ12f<g00>6S1Ig00?[S1Jf>f=O2O1O3Q11!sK$Dg00AES1KQ1Jf@f?O2O1S1LQ!t4%0O2S1MO3Q!t/01O3S1N!uf%i202mnpB1120g00BiS1O!t#%Q1Lg00CBS1PQ11O1O3!uo$CdS1Qp,2rcfAf>!u7$EQS1Rg00G2S1Sf?O2S1Tg00HYQ1Sf@g00J<S1Up,3spvg00JYS1V!x/2K7S1WQ!x'%XO1S1YO1S1Z!wc%[O1S1\O2S1]p,3FRMf8O1O4g00K\Q1SfAp,2loQ1]!s:$M;g00O0S1^!ui'lo!tJ%O3S1_p,1mfB!u-$PeS1`!x,%F!v8%Ef:f8O6g00ROS1ag00RjS1bfFfEO2Q1aQ!s:$TVS1cg00U2S1dg00UPS1eQ1J!sM%S1fO1S1g!x^$W5S1hQ1gg00WQS1ig00WnS1j!uo$!zp&kQ1jQ!zg%lO2S1mO2!t;'Q1cQ1dQ1IQ!s{%nO2Q1hQ1nQ!sL+g00XLS1o!sH$!sY$!y+&Z9S1p!s<&pQ1J!u_%!to$qO1S1rO3!sU'2g00[\S1s!sU&sQ!sI%t!sI1]DS1u!sI&u!sI&v!sI1^mS1w!sI&w!sI&x!{6'g00`US1y!vm'y!ta-zO3O2!s$1!s~$bfGfF!v,3!w3$!s>$S1{O1S1|!v6&|Q!v\:!sL$}!sL&}!sL/o!sC$!vW+!vJ${!vR1!t6$~!}+%!ua&!vB${!vJ&!sA3u!sA&u!sA5w!sA&w!sA+!s>%y!u]'y!tA+!v/3g00b7S20!}2$p,1Rp,1og00cfS21!s6%2scp,1Kp,4bailfH!s{$7p,1sp,1Qg00eNS22p,2RRfDfCg00fmS23Q1<!tG+GO2O2fBfAg00gSS24g00i8S25fFO1O1Q!sT&kO2S26f@f?f>O:p,1F!s@'j!~5'W!s%-5!s;-!s22W!{n'27O1!s/%8!s/%O1S29!s1'!s$+2S2:p,2fcQ1PQ1=O1S2;fEg00jbS2<Q1SO1O7O7f0Q1bfIfH!yR8JfIO2S2!sd$>!y+%2>!yR:!sL%?!sL&?!yR12=!yR2!s7%!yR,!t6$@O1S2A!yU2!sP%sQ!sD%B!yX2!sD%u!sD&C!y[2!sD%w!sD&D!y^/!uQ$!x=+!tM$E!ya3!v06KfJO2S2FO1S2G!ub&G!v0;!sL$H!sL&H!v02F!v03F!v01!t6$I!|\4!sM%sQ!sA4u!sA&u!sA5w!sA&w!sA+!u|'!uE$!u|+J!|\3Q!|U2Q!|P:L!so$!|P+Q!|K'HfGQ!|F1K!|F$FfEQ24Q25fJ!|<%6fDfCfB!|1'!zx&2;fIQ!zk2!wU1MfLO2O1S2J!w+&J!#50:JfNfMO2S2KO1S2L!sU&L!w[2K!w[3K!w[1!sh$M!w[5K!w[&MO1S2N!w^3K!w^&!sD$O!wa3K!wa&!sD$P!wd/!u$$!vY+!tJ$Q!wg2!u]5OfNO2S2RO1S2S!u]&S!u]2R!u]3R!u]1!sh$T!u]5R!u]&T!z:5R!uZ&T!z:5R!uW&T!z:1!tw$!uT+N!z:1!z8KP!sm$!z85LfK!z82O!z8$JfI!z8&N!z8'!#8M$!z84M!z8<!w,$QfP!z8%U!w&&U!#;t1JfRfQO2S2V!w33V!w31!sK$W!w35V!w3&W!w35V!w3&WO1S2X!w63V!w6&!sD$Y!w9/!t`$!v0+!tG$Z!w<0!u2+SfRO2S2[!u23[!u21!sK$\!u25[!u2&\!u25[!u2&\!y?5[!u/&\!y?1!tZ$!u++R!y?/!y=KT!sk$!y=5PfO!y=2S!y=$NfM!y=&R!y='!#5:$!y=4Q!y=3!v]$UfTO2!vZ21JfVfUO2S2]!vc1!s:$^!vc5]!vc&^!vc5]!vc&^!vc5]!vc&^O1S2_!vf/!tL$!u_+!tD$`!vi-!tz2WfVO2S2a!tz1!s:$b!tz5a!tz&b!tz5a!tz&b!tz5a!tz&b!x_1!tI$!tw+V!x_,!x]KX!si$!x]5TfS!x]2W!x]$RfQ!x]&V!x]'!#3_$!x]4U!x]3!vP-YfX!xc%!vM,X!#Q<&!vJ-1JfZfYO2S2c!vS%!sS'!s:$d!v_5c!v_&d!v_5c!v_&d!v_1!t-$!uZ+Y!v_-!tW2[fZO2S2e!tW1!s:$f!tW5e!tW&f!tW5e!tW&f!tW1!t-$!tW+Z!tW'!x6K\!sg$!x65XfW!x62[!x6$VfU!x6&Z!x6'!~X%!x64Y!x66!v3']f\!x6%!v0,\!x64uQ1Jf^f]O2S2g!v6%!sS'!s:$h!vB5g!vB&h!vB1!sk$!u?+]!vB+!t:2_f^O2S2i!t:1!s:$j!t:5i!t:&j!t:1!sk$!t:+^!t:%!wTK`!se$!wT5\f[!wT2_!wT$ZfY!wT&^!wT'!}O%!wT4]!wT9!un$af`!wT%!uk,`!wT4wQ1Jfbfa!sP%w!sP+a!sP'!uw'!sJ$!tv+a!uw&!so2cfb!so3b!so3!sJ$!so+bO2O3!vfKd!sc$!vf5`f_!vf2c!vf$^f]!vf&b!vf'!|#%!vf4a!vf9!uK$efd!uK3d!uK3ffe!uK-eO2O3g00lK!#]^$gfdfffUfMO6!vP$hQ1dQ1yfgffO2S2k!vg&cQ1UQ2k!#RA,!#Q{'!#Qx%lO1S2m!s2%nO1S2oO2S2pg00nFS2q!t<$O1!su$g00oiS2rQ1cQ2p!sz1!s%8;!#Rd-S2s!s3/tO2!tm$!skD!s%/WQ1YO1!s$AS2uQ2k!}l0g010CS2v!v$'7O1S2wO2Q1dO3g010cS2xQ!sF+2sO1S2yO2!tl,!#U?$S2zO1S2{O!#C'0!wB'hfgO2S2|!wB0|Q!vp%}Q!vk1Q!vf&}Q!v%'2uQ2|!#3t02v!sg$!ty'Q!tt&|Q!tl$!tW,!{TKi!tr$!{T5efd!{T2h!{T$cfb!{T&gO!{T&af`f_!{T5f!{T3!v3'jfi!uJ+!v0$1yfkfjO2S2~!v9%30!v9930!v90~!v95~!v95~!v94!tG/lfkO2S31!tG&2!tG:2!tG/31!tG431!tG431!tG1!wXKm!tb$!wX5ifh!wX2l!wX$gff!wX&k!wX'efdfc!wX5j!wX3!u{'nfmO2!ux$!uu9!sL%ofnO2S33!sO&!v--3!v-53!v-53!v-2!t,2pf!wH$4!t,54!t,54!t,54!t,/!w3Kq!tE$!w35mfl!w32p!w3$kfj!w3&o!w3'!|P%!w34n!w32!ua/rfqO2S35!ua55!ua41yfsfrO2S36!uj56!uj0!s]2tfsO2S37!s]57!s],!vGKu!su$!vG5qfp!vG2t!vG$ofn!vG&s!vG'!{?%!vG4r!#;\7!u9%vfuO2!u641yfwfvO2!u<,g011?!tM$!u/$fwfjO4g012hS38Q11Q11Q38g013BS39Q39!vJ'D!#J,-yO2S3:O1!#s}%1O2S3;!#@W+>Q39O1g014fS3<!sy$9g015:Q11g015Ng015lS3=g016JS3>!#9^$6cS3?O4S3@g017<Q3=Q3>g017]Q12Q3?g018;O6S3AQ39O4S3Bg018Y!t-$@Q!s<+Cf1g0192S3D!t|$O1O6Q1FQ39f0O2S3EO3S3F!uN+g01:XS3Gf0!uF+yO2!uC&!#Xz%g01<<S3Hf0O!ub$IQ1cQ!s5%Q1sQ3:O!#5?11u!s;$!wR%!s9%3Hf1!#H[0zO2S3JO1S3KO3!#wE$!sb$!tC&!t|%LQ1hf0Q1jQ1XO1S3MO2O2S3NQ38!sS$2Q1Cg01=fS3Og01?MS3Pg01A4S3Q!t5$g01B\S3RQ3=Q12f4!#DW$Ug01C9S3S!s=,f2O2!y7$CVS3T!ua$3i211hpB0121O2!#y8&21opB1122S3UO!#=e'i232g!sR%3O2i241b!s3$4O2Q!yq-Q!yl53JO1Q!yV'!w`-Q!w[0!vL$V!w^+!wJ03K!wE5J!wEC{!#Dd$!w?&!uA/!u;'!u6%!~WKzfyfx!~W6vfu!~W2y!~W$tfs!~W&x!~W'rfqfp!~W5w!~W3!vg:!uP'|O2S3W!vsG!sP$X!vs91sQ3W!{?7W!vxC}O2S3YO1S3Z!v~@!x}:Y!tm+!{Q$[!#3_2Q!#3Z&Q3BQ3Cf2Q!~H/3E!sV,!ud2}!~6-!yV1Z!u\5Y!u\C~!yV012Q!}K1Q3OQ3PQ!}<&Q!}7+5!}7&Q!}2+5!}2'Q!},'!}$1!|{%!v]3!zUK~f}f|!zU6zfy!zU2}!zU$xfw!zU&|!zU'vfuft!zU5{!zU2!zL9p+01@O2S3\!wN+4!wN+!xB<4!xBJ!t++]!{'=\!{'7\!xMBp+01AO2S3^O1S3_!xVU7!xV47!xVR!{|1^!v]+5!v]E5Q!#;C41O2S3`!vg21!vg/!uf$aO!#;A/!v8&!#BW$!vD&3_!vn5^!vn42!vn4B!|@Y8!vh48!vhP!|8Jp+01C!tu$!v&%!|A5~f}!|A1!uK'2f|f{!|D%!sb%!|G&!#8a$!|G3!zr$!#eV<!t$+C!#X6$!xb$7O2S3b!xeC8!xe64O2S3c!xe24!xe/D!#@}2Q3Hf4!xb-4!x84DO2S3d!|f7d!xv45!sd4EO2S3eO1S3f!x|U;!x|4;!x|Q!v`@9!v`65O2S3g!v`25!v`/E!v`75!#DZ$h!vc&5O1Q3f!vO5e!vO46!vO4F!|GY<!vI4<!vIN!|ENG!ts$!v$%!|E4!|f,!|K5FO2O2!|A$!{{&!|Q'E!|Q'!#:]$!|Q7D!|Q6!xC9;!xC67!#6C-!x@$8!x@/H!x@78!{z-8!wk4HO2S3i!{z7i!xQ49!sd4IO2S3jO1S3k!xWU?!xW4?!xWO!u|/9!u|/I!u|79!{>%l!v#&!w6$k!uk5j!uk4:!uk4J!{>Y@!ue4@!ueL!{<NK!tq$!u~%!{<8!{]%!{<5J!{<'E!zf&!{<'I!{<&p!#9a1!{E7H!#8p73Gf;!wh/K!wh7<!zf-<!w;4LO2S3m!zf7m!wy4=!sd4MO2S3nO1S3o!x#UC!x#4C!x#M!u[2=!zE%p!u^&=O1Q3o!uJ5n!uJ4>!uJ4N!zEYD!uD4D!uDJ!zCNO!to$!w@%!zC8!zd%!zC5N!zC'I!yd&!zC'M!zC-!#7_-!zC7L!$2[:3Hf?!y|-?!vr4O!vr$!wU3!sG-P!#@l$!wa0A!sm4QO2S3q!wdWG!wd4G!wdK!yW0q!tt4B!tt4R!yWYH!tq4H!tqH!yUNS!tm$!vh%!yU8!yv%!yU5R!yU'M!xv&!yU'Q!yU-!#5x-!yU7P!#{V<!t7+S!xv6D!w$4T!w$YK!w$4K!w$Hg01E=S3r!#WH,!#?D;JQ3Dp+01W!#Qa'i253gh1!t#$5O2S3s!snGK!#RQ3!#Xv&!ul&!tZK!sj6S3t!#Ye/!tSA+01X!sg15S3u!tV'g01EX!z&&!wd&V!xv$fIO5g01GC!su$tfEf=O4O4Q!uu,u!zxNX!vr$!t+$!zx9T!yT$!zx5W!zx'!{]%!zx,V!zx-Pp!{b+!zx8U!#X&5!vS<M!vS&Z!vS+g01G]!vB1[!t@$fNf1f0O7Q!#^92!t$9O!#XU@2O1!#X\%O3Q2r!|O,!s?$!#h}$!#>\32!#7^,!}1$j!$T'0!$$k$3vO1S3wO1S3xO1S3y!#7r$1!tK,1O1Q!$ac$O!~74f1!~4+O1S3z!yP%i261g!|o$6S3!#y\'!{L'!v1JP!v1A3!v1;3!v1>3!v1-!sN$!ud%!tr3!z|N]p+01\!xf$!z|9Yp+01X!z|5\!z|'!{a%!z|,[!z|-Up!{f+!z|8Z!#`$;!vr9R!vrA5!vr;5!vr5!#RN0!vf3!tUAS!tU1!#]B26!tU%1!tU4!s?$!#]=$!xI46!xI-6!ta,!{//2!{/'!zf'!za%O!#JNRap+01`p+01_!xb9!y'%!xb5`!xb'[!x'&!xb'_!xb-!yG%p+01W!xb8^!#RmKU!#Rm53O2S3|!w72!sb$Gf4!w74!s?$!#[j$!xf+!#Ov/!w'55!w'@!tD/:!tD%5!tD4!s?$!#YN$!xU4:!xU-:!tP96!tP=!xSNep+01dp+01c!xS9!xt%!xS5d!xS'_!wt&!xS'c!xS-!#3=-!xS7b!#O{:<!vS%7!vS4=!vS%8!wq/!#MJ/!vG59!vG=g01IGS3}!yq;[!yq1!sK&!zI,f0!z-&:O2S3~!#?D%2f5!s=&WO2S40fOO6!z~/4!s\'9!#RL$!s@,!s=%XO2S4!t50!s@'<O2S4!$?yLp+01!s'$kp+01j!xO9hp+01g!xO5k!xO'fp+01e!xO,j!xO-!yP%!x9$!xO8i!xO/!wD%!~&141Q3~!u{7YO2!s0&;O2S43O3g01IcS44!ws,9!sZ,>!#<Z$f0f0f[n10112200021012600i271e!wc$7!s|&ZO2Q42f0!wa%39fZ!$yp&39f[f=O3!tw%39f\!$x7$1J@S45Q39f?Q39!wINop+01np+01m!wI9!we%!wI5n!wI'ip+01h!wI,m!wI-gp!wj+!wI8l!wI10126Q3}Q39f]!#D51!v7%^O2!#;y%!|O'F!#:G:G!}C%2!#4p6G!#4p,G!}O93!#4pf22p+021p+020!v|9!w@%!v|421!v|'!|1%!v|+20!v|-j!wE,!v|8o!v|/i283AI1!u=$8i293GM!s3%9i2:4Hgh'!s4$:i2;3!s3$012;!wH5]O2S46Q46!wK/E!wK%^!wK4!wd$Hf_!wK7F!wK-F!wK9`!#5t?J!%#+'sc!v9$p+01cO4!$^N$!vi+0O!$^T&!tK'!#RM/21O2S47O1S48!t^%48!tZ+!s[/wQ!sL%9!sL&9Q1j!#I8$!sQ4u!sQ&:!sQ&:!#Io%3xO1S4;O1S4<!s\+c!$4c$LFS4=!s^&!$uN%4>Q1iQ!%#k$28O!tw$?O!#Ce&!zDM3!zI,!zD9!~c%!zD52!zD'm!}c&!zD'1!zD-k!zI,!zD720!#]n:!wM13O2O1S4@!vQ&@!wJ:!sX-4O2S4AO1S4B!s[&B!wY@!sQ$C!sQ&CQ!wI2Q4=!sI&D!wD&DQ!w4-!tU=5O2S4EO1S4F!t&&F!tU@!sQ$G!sQ&G!tU8!sI$!$wk%4H!tU+!xaN7p+0!we$25!xa8!y&&!xa56!xa&!#4d%!xa,5!xa-!#9'-!xa74!xa<!vX07!xa%I!v&&I!vU?!s]-8O2S4JO1S4K!s`&K!vd8!sI$!$vt%4L!vd,!t$=9O2S4MO1S4N!t$&N!t$8!sI$O!t$&O!t$&!wdN!vC$:!t@%!wd8!x,%!wd5:!wd'5!w,&!wd'9!wd,!~M0!wd78!wd<!v'0;!wd%P!v$&P!v$7!sU-<!sU%Q!v4&Q!v4+!#8],T!#8]$m!#8]6T!#8],T!#8]'S4R!#8`/n!#8`:!sr0U!sr-U!sr-Sf=!t[,!s?$HfnO1O3g01MlS4T!x/$!#8|%!$ZSR!s%>W!s%:!sA>WQ4!$\E/!s$%S4U!s;5!s$SS4V!$Rp-S4WQ1c!s8,!um~!um&WQ!u=iXO2S4YO2S4Zg01OWS4[!$Kd$P1S4\Q1<p,2spO2S4]O2!xg%!%>l$Q4]O3S4^eS4_Q4^g01P[S4`Q1kQ1lO2S4!$^+'kO2S4b!|-'l!{C%1dQ1m!#i;,000S4c!sK'!sY$dg01QCS4eg01Q_S4f!t&%f!#iz$000i2<2HapB012<S4gQ4dQ4e!si'!t'/!sF$hp-0!#kG&2g01RCS4ig01RcS4jg01SOS4kg01T;S4l!sI%TdS4m!s1%UMS4nQ!s%'g01UlS4o!vb%pO1S4qO1S4rO2S4sQ!sf$Q!sa$Q4qO2S4t!s:1nQ!sb$2S4u!s9'oO2S4vO3S4wO!#L{$VKS4xO2Q4iQ4jQ4kQ!te'W7S4y!s1&`!uF$V!#8B%S4zQ4tO3!t<1!x,${Q4vO3O3Q4xO2g01XAS4|Q4jO1!s<$1A!s2$g01XaS4}!s^$}!t2%Y?S4~Q12O1f3!s;,]S50Q12f2O2S5!s@$!sJ%O4O4f1Q!si-!s+&!sU%3O2S52!sU/S53!s5/!sp1g01Z;S54!s7$g01ZYS55g01[=S56!s;'[hS57g01\GS58Q58g01\gS59g01]GS5:Q!sQ&Q57Q!sG$Q!sB%kS5;!sB7f5O6S5<g01^OS5=!se:_3S5!$Tx%_^S5?Q12Q2mO2S5@g01`AS5Ag01`hS5BQ12Q3yO2S5C!uI$aKS5DO7O7Q1PQ58O1Q55!t47Q!tK9Q!tF$Q!tA%16O2S5Eg01akS5F!s<'W!%Nz$2S5GO4Q5D!t:F:!tQV!uQ$1dO2S5HQ5AQ!t<,!s^AG!sS$@!sS&!tk/!tTW!tI%E!st&S5I!sVBE!sV$C!tL+S5JO8O8O8g01bR!s`,9O2S5Kg01c4f0f2Q4[g01cfS5Lg01dFS5MO2S5NQ1CQ!s9%ff0f2O2Q5MO3dg01eR!v>%f1O3O4S5Oi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#wA$@i2A4__x!#lL$Ai2B4__x!#]%$Bi2C4__p!sP%C!#5A-Q1af3Q1cf!#=Z$S5P!#7o&f1f3!#?'%cQ1df4O2S5QQ1cf4f3!#@6/f3O2Q1cf3!#>E%!#7]-!#6d,@!s+$A!s+$B!s+$Cf0!#77&!#Kp/DO2O1S5RO2Q3HftO1Q5RQ3Hf[O1f@f5fdO7i2D7__arith!v'$Di2E7__sat12!s7$Ei2F!s7&3!s7$Fi2G7heq_spv!s7$Gi2H5ATOPR!s5$Hi2I1H!v@$If0!#@1$4S!#AR/o!#AR?!#AU,V!#AU,V!#T$8p!sr9!sm0W!sm-W!sm+!$-81X!sK-X!t:9s!t::!#Bm+4ZQ4_Q4^Q4aQ4cQ4gQ4hQ12Q!#8S%!#8O&!#7M%1O2S5SQ!#6w%!#39;J!}n,JO8Q5KQ5O!{A%!{5%!{+%!z|%!zI%Q3LQ1cf0!#D~&5T!y{,!tC$UQ5P!#=Q/@f0Q!#XN$f6O!xh%D!xn%!xc%!xX%!xO'J2H0!t>$J!xV&1f0O2n20010!s#$12!s/&!xv,!sD-211000!s'$Q4RQ45Q!$Km22>!#XZ$D!wC%!#gH$11fsO2S5V!#gH'j!s\&+02?!s\+S5Wp+01U!#gU%DQ5W!sd&rO2S5XO3!t@$2!%?R$p+02@!sg$!t@%!v]+hf0!%?[%S5Yi2K3msk!tE$Kp+01^!t=$!#L%$!z',!tR&Q1h!s0$!%@C&!t=&!#M4+@O2S5Z!s;$CQ1!zH$yp+02Bp+02AO2O3i2L1z!t=$Lg01f!tg%!sJ$A!sg+[Q5Zp+01JO4Q4\Q1<!#NE%5Z!u+%\g01fMQ5Z!z_C!#E#%jQ1;O1S5]O2Q!#Dy'!s4$!#Dy%iQ1k!s7$S5^!#4M0!#DD%!#Dl$5]!#Dl+!#Df$!#Dc/!sb012<!#6E/!#Be0Q4{Q4w!#B,%S5_!sE4!#D4'!#D%'y!s+$zQ4uO3Q4vO3S5`!#Bp'Q!#Bk5!#Au&!#B[%!s632!s623Q52O4O4O4!}nD!#<S9<!#?WG!$&R%2S5aQ5A!#>B%4XO2!#=d5!#@eTg01h6S5b!t?,3wO2S5c!t7&2oO2O3!tG$a!#@hJ!#>{@g01hYS5dQ5c!swhcQ5F!#?t+!#@hC!#@;Edg01i@S5eQ!#BR+kO2S5fQ1<O3!w>+!#@S$!#7/B!#>}$!#>u$!#>m?!xB$2!|&$Uf!$}t$f2!}&'f4!#?,'5!#?,&5QQ1hf4!|V$!#>c9!#>i@4W!#3Q%Hp+02GO2S5g!#S\-!#4V+!sB$hf6p!$Cx&Mp+01QO8!#8o4i2M!#>e%4!s7$Mi2N!s7&5!s7$N!#99-O2!#7D%2Q5\Q5[!#7:%D!#7O%uO2S5iQ1D!#]A2g01icS5jQ10!$xE$jCS5kp,1RO1Q5LQ!s@'O2S5lg01kbS5mg01l?S5np+02Ag01l]S5oQ1>Q11Q12f0g01nDS5pp+02Dg0202S5qQ5j!$=s$O2S5rQ5rg020MQ5rO1S5sg020iS5t!sI%g021I!#P-'4S5uf1O5O2Q1di2O1xi2P1a!#vM$O!#vM&P00!#?W$dO2!u0$lg021gS5vg022ES5wQ1K!#:>%Cp+02BO2S5xO1S5y!$Nh'2BO2!#;9$z!uF&5lQ5yQ5t!v?'23kS5{p,2scQ!x+$2DO3f0O4!sJ+!t/-4S5|!tu2000S5}!t'+f0!t&/5SS5~f0g027ES60Q5L!v'%7bS61Q1U!#Ee%+02D!t4$O2S62!#ZV%!#53$63g028?S64Q!#UO,!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^rO1!s$~!s$~!s$~!s$~!s$~!s$~!s$OS65Q1U!#<O+1Q!#<J$EQ5qQ5r!s%$sQ5uf2!#;k%!#;a4!#BX$66Q1Ug029fS67g02;HS68Q68g02;eS69Q1uQ62O1O1Q67O2S6:Q6!$-w$6:O4S6;O2Q63Q6;n!#Q0'000!#9v,!#;V%!#:;$4Q!#;D0112600!sa25|!s7-100g02=MS6<!#@/%!%%W'1f0O5S6=i2Q3st3i2R2m3n20!t,'12012Q12R!#vS6!#R&$!#vS4BO!#vS%=p+02<!#vS+!$xj&p!#wY1!#vS6!$xs,S6>!$4;%!#QZ$!$8\+!$<S-2Q3HfYO!$8,&12f0Q5nQ!%-d&y!x17100!#TS&!#R\%2v!#YO&!$+X+lO1S6?O2S6@O2S6AQ!#Ro&!t@&f!sk'LS6B!sn&!sk&6BQ4[!s6,O2Q6Ag02?5!sG+@!#RTH6?!#RL-!t\%C!#RO%6@!#RD=6?!#RD?!sb012<Q!#[L6!#[BO!#LH]Q!#LC%fQ14!w=$!#L=/!#\@D!#\-$5UQ1hf1!uQ$!#\'::!#\';M!#I|53O6!ya&XO1g02?XS6DQ6?O1O2g02@6!x<+?!x<D!vz2!#T^%!w#,!#iREBQ12!xq$!#j}'!v79Q6Cf0!u]:!uQ/!$FF1u!$Zp$2BO1O6fW!#Lp'!uZ&!#5{$BfuO2O3S6EeQ6EQ3}!}7/!$'A4!#L_&Q!#Lt/lQ5mQ!#L_$BQ5of!#K12Q5vQ!#K#$62O1S6F!#Jp+C!#Jp$!#Jm+6F!#Ii'Q!#Jh0E!#Jh5!#I_%4S6G!#Jh4!so-~fwQ!#JP&Q61Q63Q64Q65Q1Uf!#8L&HQ1UQ67Q68Q6:Q6H!#8$,I!#8$%I!#8$H!sL26G!#7k0Q6=!#7AJ!#aa$!#7A4C!#7A&>p+02=!#7A+B!#7A,<p!#7F'!#7A7A!$DS3L!x7,AQ5o!xw&!x<+S6JQ5LQ4[Q5Lf0O2S6K!#p5$!xn1Q3H!%kz$!s]&f0O3!wA$!sQ1D!sQ&\!sQ3!z3Jf1!yt3!#Oc$Gp+02FO2S6LO1S6M!z',F!z'4M!z';H!z'6!t#&4S6N!z'Bz!z'0!#QP$6L!#QA0O!z@+Q3Hf]O1!zE&P!zE-8Q!#?\%L!#?\,QQ6P!zZ%QO4S6RO2Q6OQ6R!zZ?G!zZ%F!zZ5N!zZSg02@YS6S!$6~%2ra!z]']O2S6Tp,2gpp,2tpp!#UA'p,2t2p,2s1!{15!%/e&!#h8%!{1,E!{1-!#@1$p+02=p,2a1p,2s3p,2s8p,2s9p,3s10!s+$1p,2t3p,2t4p,2t5p,2t6OK!{e6!%0J/i2S2ZRpB112Sf1!zi3C!zi&[!{s0UQ5MO3Q!#_H&!s[+!#n]$S6V!sF&CQ12f2f1O3S6W!#:f$S6X!s>&1f0O3S6Y!sd,!#q_$6Z!sd$S6[!#>K%6[!sX&3f2O3S6\!s>%g02BH!t@%f!#o[-!zS$0000i2T1m!~<$Ti2U1n!s1$US6]!u/&6X!ul$T!s+$US6^f0!ul&E!ul&]!ul%S6_!#{<%S6`!#9B%!s9$O3S6a!}6,!#`u&!#p_$4[Q1Df0!#b6%D!sM,I!sR$O2!#BV$!#I5&!sJ1Kp+02J!sJ,!sG&f2!$k{%N!#>T,0!$l2&!sE$!&N>+!#:bLvQ5wf3!#35+M!#351f3!#34:O!#345N!si%4!#31@p+01B!#345!uv%!sj&2S6b!#3C0c!#3C/d!#3C'd!#3C6b!#3C,eQ6d!#3C$eO4S6fO2Q6cQ6f!#3C>N!#3C$M!#3C4!#32BQ!#3,/!~z3!xu&!~z>M!~z'!yj%!~z,L!~z-Fp+02Ep+02D!~zlK!~z1V2NN!y{$Vi2W2G!s2%Wi2X3GNY!s3$Xf1!z~6L!sr$!y[%M!{#-Q3[!{$7S6g!{'+!sI$!{+,S6hg02BhS6if!wT$N!#B;$!#<p'6if4p!zI$!#<^16if!vE$Q!#<LPQ5vf1O1!{X53bp+02SO3f7!{X-!{1&G!{1<Sp+02RO2S6j!{11k!{10i!{1+l!{17j!{1-mQ6l!{1%mO4S6nO2Q6kQ6n!{1?S!{1%R!{1sO!wY$!{1?!uq$o!tT%M!y2$!{4,!%,e,!#5I%p!|$&!{4i!%-A/i2Y2EQ!z/$Y!#;0'6if!tX$PO2S6p!#:V%!{8%a!sI,1f0!$4v%!zb$1!#:s$!#:p&q!s;&!#7R%!s['2f1!s[&S6r!#:j&!$L&$1!#:j$!#:g'DNS6s!#:j>pB0124!s+$P!tn&6q!uA$4!s+$Pf0f7!w4$f1!ts+!s7%!#rQ%1!xt$!}a6Up+02T!}a,6gQ6h!|;4!#Yp3!{^&L!{^<Xp+02WO2S6t!{^1u!{^0n!{^+v!{^7t!{^-wQ6v!{^%wO4S6xO2Q6uQ6x!{^?X!{^%WO5!{9LT!vH$!{9?!%,{&2Rp+02!%,{+2!%,{,2Pp!|,/!{6iU!$mw112V!#78$!#71$!y6$0!xO3!uF%O2O1S6!#u%,S!$qE$!x~+!s>'UO2S6z!#?N?Q6z!#7I-g02F>!$UB1V!t>%{Q1dO2g02F^S6|Q!#Ar%{!#Ar%}Q1OQ6}O1O2Q!sD+!sn1W!zW%!sU$~!sU$~!#@h5!z\;M!z\<Yp!y3$2S70!z\071!z\0o!z\'72!z\670!z\,73Q7!$[T$73O4S74O2Q71Q74!z\?Y!z\%X!z\N!}e%!z\?X!z\'!#9p$!z\,W!z\-Qp!za,!z\kV!$z~5!x>3X!x>,75!$Zi/pO1Q3H!$5~$!$Zl5pO!$>5+p!$>57p+01KO!$@@;!t6'qO!%?E12ZO2O1O3fY!sK1!t[%K!t[$!#dB&p+01LO!$84$!$8`&!sr0\!{^$76!#e#&fw!%75&rO1f0O6i2Z1E!sB$Z!$BT&!u]/q!u]-q!u]<LO!$BwIr!su-r!su<M!su9!v,,sO1Q76!$xs$!t+-t!t+-t!t+<P!t+9g02G>S77!t4,v!w`4_!vl%8O3f0!s6$p+01Df6O3O2i2[1P!vg$[i2\2_!$FI$\!$@qS!sJ$1000!zI1!tW1Y!y9%g02G]!s6$Q1d!sS$LQ45Q5Lg02H@S79!#ET'g02H`S7:!y&$f2!#EY$S7;!#=_$Q!s?%[!#>`$LQ6KQ7;!#F8+!sD%^f4!#F8%!s<$f1Q79O3i2]2Ti!va$]!#@T'!sW%]f3O2S7<!#@7$!vx%5LQ5M!s_$S7=g02IA!#3b&!uO%`p!#8p&_f4f3O7!u5+JjS7>Q7:!&bC$!sR+_O2S7?O1f4O2!sD$IQ!s5'!#AY,5LQ!sc/!t<+O2S7@O1f5!sc,!s5&!sc&!#lo&!$D#0a!sc+A!}3+!t12+02b!sQ$O2S7B!$GE$S7CQ7:f0f6!tkGbO2S7DO1f7!tk,!s5&!#CN&7E!{$'!~:$!zR+2R!#h3$!t$/7A!u^+!v}%5O2S7F!tVE!u8$G!u8%!tV'!s5&!vC13}!xj,`!sT$!yX,!v81c!uV+H!uG%S7I!#FQ/!tY:cO2S7JO1f8!tY,!s5&!v1+K!v1-4f0Q5Mf2!v+0CQ5M!t9'!v_'!u2'>Q7I!sE&!u1&!sh$O3S7L!tf>dO2S7MO1f9O2S7N!ti'!s8+O!vG0!ti-g02KGQ7I!%4P$!|,'!ti%!u?&f0Q5NO1Q7Kg02KeQ7NQ7O!#PO$r!ta'N!vW0O!s4$!$nX'!wZ$!u#2eO2S7P!#qn$!sb0!u/%!s@1cf;!#4,1fO2S7QO1!$Rk$!t1-7QO1f;!s`&g02L!~=$!%$P+gp+02Zf<f;f0O7i2^2T!$@t$^!#9s$!tS/!sq2Ml!sq?!sk,!#6K4!#6k$212^!s+AQ1cf4Q78!$N8$5Lg02OWS7RQ7FQ7:!#_j%wO1O1S7S!|M%T!y@%7L!xB%S7U!sa%!x4$!yH+Rf0!sg,x!sg%V!|N00124!#3k$g02P5!#{r&U!t@&!#D?-WO2S7X!#>2060!sX0x!sX1YO2!s5/Z!#>J&!#vY7`!sm,y!sm1[!#{w-!sH%z!sH/O!$OV0!sH%{!sH1!#|F=!sV%|!tB1\!#|Z?!t7%7\!s~0!sK$!$Y<AS!#xmGg02PSS!&=G$5E!$IQ&!tk,^O3S7_Q5FQ7_!#y0A!u3$@!wy+Q60f0!sq/`Q7`!~}$!#|C$!v`/~!v`21!#yw9!#|V5Q6DQ7WO1S7ag02Q6!s3$!#yu'7aQ60Q7X!t+-3!#yn%6DQ7YO1S7b!#:{,RQ5M!#:]$7O2S7c!z{/!#?]%Q61f6Q7YO2S7d!{g/Q5M!#8-'!{T&!#kt161!#W|/h!#kD%7e!yA&1h!sF&!sU+!#Wv+!sI%S7fQ7e!sF,3f!#:>0g02QZ!#W{%0!#W{;T!s+$U!tm&7f!wZ$!#kZ%f0f7Q7[!$`FE1!$W;95`!$VP3!$VN15!$VI43Q53!$V7G!$juE!$U{&2l!z7%g!$S[g!s|%5!{5+h!{{$!t&5!$-/E!z0$7hQ7^!$-&+!$S;O!wE,1c!$l_$S7i!#6$%2!$Rj$hf2!$S;$!|f-!#4F-!}>%!s+$!$Rb%!#Mn3gO!#M]%~O1f<f7f=O5!}O:!$+H'!s-$I!|]1d!za&eQ7:Q7bf6O2g02R:Q7Yf!$gGB!$Uo%!$2|U!$2q<!$vq83O6S7jO7S7k!x;J!$0#$!$[n$E!x;1!x9F!$XB'aQ3Lf!#O;%1dQ1Uf1!w{8!wu'!$o8%3Hf}!$9Z&!s2%fX!wF&!wf<!$kTV!w0EI!vN,I!$60F3LQ5U!uM/f0f;!$5t=!ys'4O6Q7Zf0O6!s7$!y|2T!y|,Ff1O6Q7:!#yQ%_Q7SO2!#@[$lg02Rg!s<'f5O3!#G^+l!#7>$!#8m$!sa%`Q7VO!|w%!sJ%c!#8^,f0Q1dfJ!sg,:Q1d!#J2$!sn&!s;+7O2Q7Uf0Q79g02SJS7mf7!#G7,79!sZ09Q5LQ5Lp-0f0g02SjS7nQ4en01124!#]m%!#7q$7g02TGS7o!#9t$6Q7nQ77Q7nf0O2S7!$w{$Ii2_3TB!v~%_!s+/i2`2IL!s2$`O!$w}$]!ta'<Q79O3!$0O$Q79!sE'!tS-100f0!#=C%]i2a2b!#EZ$a!ul&1O2Q7mf1O1O6i2b2Hi!si$bi2c1!s1%c!#jW%!#`$$!%tC$45g02TcS7q!#M`%\p+02[O2S7rQ7q!$^542VGS7sp,1R!|F$!%jp'7tQ5mQ1e!#HE$dO2S7uQ!sO&2oQ5v!$&R$Q1!$w2%!$Hb%Q1p!s6$5oQ5p!#c[%R!#c[;^p+02]O2S7v!#C]0w!#c[/tO!#c[&x!#c[6v!#c[,yQ7xO2O2Q7yO4S7zO2Q7wQ7z!#c[>^O3S7{!$Jb1Q1p!wB$5S7|!#a9%!$I:1P0!y<$}!v<$O1g02WjS7~p,1Rg02YNS80!#b&$g02[9S81!wU$Q7qg02\_S82!v]&1!v]21!v]2S!v]<_!u4%2S83!v]084!v]0u!v]'85!v]683O1S86!v`'87Q8!#X+$87O4S88O2Q84Q88!v`?_O3S89!v`62!v`$8:!v`<S8;O2g02^HS8<g02`1S8=!v4'8;O2f0O2O2i2d1r!{[$d!v4&Q!v4<]!w-$O2S8>!v41?!v40s!v4+@!v47>!yk,8AQ8@!v1%AO4S8BO2Q8?Q8B!v1;S8C!{?%3S8DO3S8E!ta&O1Q8E!vQ%\Q7}p,1KO5!#lp%!s/0!#jzI!#m'$!#jz>\O2O2S8Fp+02Wp!#ij$!#j}&!%qZ,!#kl&!#sO%!#j}h!%r6,S8G!#T1%T!#3]$Q7r!#3^&8H!#7W$!#p33!#3t%7tf0!#4$8!~Y$S8I!|M/!s:&J!|Q&!zT7!{Y&KO5!zU>LO2S8M!~:&Q!~5%Q!~0'Q!~'%]Q7qQ!}~'!s|&N!t[,8K!}~0T!zp67?!za1!$>i0v!za+!$>i67?!za-QQ8!$>i$8QO4S8RO2Q8OQ8!$>i?`O3S8S!v>6!t$$!v;?TO2Q8<Q8=Q8NQ8T!}\'!}W&7{O3S8!yh$]!{Z%U!t?%]Q8M!{ZdZ!{_%!{Z>]!{Z%Vp!#}k'!{Z,\!{Z-V!{_-!{Zk[!{Z/WO7S8Xf0!#AL$!sE%!$N%6L!$1H,!{D&f0Q!zA%Y!zAKf1Q!w^,!s3&!w]6Z!w]-Z!w]+Y!w]%g02`Pg02b4Q12!#:g%cVg02e8S8[Q2oO1S8\O1!sD$!%T:$B0000O5S8]i2e1cn0112e!#@o&S8^!xF+8W!$KA'!#jK%d!v'7!sX-!xxT!xa5f0!x^~!x^2!uU&K!uU@!xZ4f0!xOHf1!}#&1d!xH;_!xH-_!xH&f0!xG%Q8]!w`1!w'oQ1dO1O1S8`!w/~!w/5Lg02fdS8a!yW2\!z\3!#<=\!#;~/!uU+!#;r~1O7S8bO8!#3'E1d!yPA\!~y&1d!yQ-L!yQ2!#@-$cp!#@-+c!#@-&1d!yRC8bO7eQ5n!tY$!#<q,8>!#FA'!#G~48J!#9Q?!$0L$hYQ8dO1O!w6$[f1O6Q1I!s~$S8ep+02NO6!#6FGQ8eQ8dO2S8f!vL&S8g!vOB8M!#:{&I!vO;h!vO-h!vO'8f!vO%S8i!vR>GO7e!#@y<Q5M!#@z,8gQ8i!#;i'S8j!#;u4!sv%!{k4[Q7t!#7N4!s\/8!tS>79Q!t:<S8k!#Q|%1!uQ$!#Qx$aQ1J!#@v%P!#@v6r!#@v0l!#@v/r!#@v'm!#@v6r!#@v,nQ8!%@I$8nO4S8oO2Q8lQ8o!#HY<!~8$\O3S8q!yc$!yv$i;S8r!t{%!sG&!sB%4!ym6!$6j4!sp'!#@CL!#6,$p!#@C=[O!$4s%!#6;$!#@@+Z!#:`,!#3{%+02R!#4$k!'M&/S8seQ8sei2f2MZ!xH$fi2g3AI!#\B$gi2h3SCZ!{s$h!#UP$OQ75O1!#IM%!#NA$!#9'$!~D&O!$L,0!sN/[p!$4<&Q!$au71e!#3R$!#JF$t!$LD7!we57{p+02]!zw/WO7i2i3AV!#^s$i!$,_'8H!#\&$6]Q6^f0Q1e!#J_%u!$XP%!#YX$Q!s6$!%Ho+!$81/^!#3]$v!s@$!%im'6O!$[c$8w!'-R+5Q2z!#;q$xO2S8y!#3\%Lg02jhp!#z\/^p+02QO4Q1hQ8vQ8xO2!#fl{!#k<EB!u{$!u+$z!#f#%S8{!#m'Ag02lR!tAYFQ5H!#g7&6S8|!#n=B!#hF-!%\2U7^!%\208}Q8{!%B0&!#h^M8y!#m_%!&U:%7n!#t%%8~!$9?'f2O2S90!%YK$!yE0!s8$hf3!w/$O!%Y]@!%YQ&uQ7MO1S91Q4<O2Q91f5f;fX!#n'B!s+$IQ86p+01m!%P8+!tX%Q86!#}C$86!tZ&!#fW%!%B}$!$5n'92!#Fb6!$Es:U!#8g6A!#8g/93!#8g/w!#8g&94!#8g6A!#8g+95Q9!$78$95O4S96O2Q93Q96!#R_>a!$Ed$`O5S97!#7rK!#\N$!#7r2!~J$98!#5++!#7h+!&FV,!#E9&!#8\%!#7hh^!#GA7m6S99!#:hCS!to%!#:hL!#;o$!#:h39!#:\%!#8H$!ur,^!ur-!um&+02V!url!'\2,S9:g02nnS9;Q1Sg030QS9<Q38!+9]%!s/o@!s%$aQ1CQ9<f:Q22g031XS9=!vT5f9f8!vN$!vI%!vz$O2S9>p!#>H0+02kp+02jO2O2f7f6f5f4f3f2f1!vM,!sU%g033!{\$!$y#'UQ1Ug034iS9@!#9a&nO1O1S9AO2Q68!s;$8O1S9B!tP+CO2S9DO2S9E!s~+6US9FO2S9!'}Z'UQ9FQ9CO2O2S9H!wvNO!wv%!sl%j!%zw8!&&U$S9IO!%7N-9JO2S9K!xW'f!&4o-3Q1ag038CS9LQ4iQ5jQ12Q1!tl$!$x3$2!#4X+kp+01_O2S9N!u?$NQ3MO2O4Q4|Q9MO1S9O!~b%h!$EN$ag039dS9PQ1S!s=/Q1RQ1S!~B%QQ!+=9%!#5,%_!#hX;!x='S9R!#5<0S!#5<-p+01B!#5?'T!#5?59R!#5?,UQ9T!#5?$UO4S9VO2Q9SQ9V!#5?>kO3S9Wf0O!'rV'i2j2m!&?I$jO2i2k3a7!s5%kO2i2l3a6!s5%lO2i2m3a5!s5%mO2i2n3a4!s5%nO2i2o3a3!s5%oO2i2p3a2!s5%pO2i2q3a1!s5%qO2i2r3t!s5&rO2i2s3t0!s5%sO2S9Xi2t3ms!s8%tQ9<!#9S3!#7O+!$=+'tQ9:g03;E!sP%!#:?&]p!$MW&Tfvp!#B6/Np+02FfPfufQ!#5=Hp!#XY+!#4xdp,1F!{B$fHf!%'<$f!&lT&45g03=:S9Y!&lM3p+01VO3S9ZO2Q9YQ!&m#3f!z<$!&lj&p+01XO3!%r%%!&lm2i2u1s!s3$uf|!$5O%3Qp+02bQ9ZO2g03>`p!$MP/bQ9!ux$VO5O6i2v3Ho!wn%vi2w2!s2&w!%X}%!$Rh,!%jI1p!$LH$!tY&!tu$DQ3GfvO1f`O6f!$w7%^Q9<Q9X!#7e~!#7e&;Q22Q!#7`@!#7S6lp!|h$!#7S>9?Q9EQ9GQ!#66U!#5U8S9!'IW%!#5S$!#5H4lp!&_I$S9\Q1UQ9\!#5H&!#5@&i!#5%&!#5;'!s8,!#512`!#51;!us'S9]!#510^!#512C!#51'_!#516]!#51,`Q9!'Ab$9`O4S9aO2Q9^Q9a!#51>lO3!#5-+S9b!#Mi%j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!#F\KW!#F\6H!v;1!$}c0y!v8+!$}c67H!v8-eQ9!$}c$9eO4S9fO2Q9cQ9!$}c?c!x^%b!#Cc+f2!$c,$!|[~f=!|[Ynp+02m!|[~!|[7!|XAnp+01bO2S9g!|X$g!|X3k!|X4k!|X<b!|X<!up'S9h!yC1i!|X3E!yF+j!|X7h!yF-kQ9j!yF%kO4S9lO2Q9iQ9l!yF?n!|X/!|Um!z&~>!z&<:!z&?o!ud%!z&~!z&Top+01cO2S9m!z&$m!z&3l!z&4l!z&<c!z&<!up'S9n!z&1o!z&3F!z&+p!z&7n!z&-qQ9p!z&%qO4S9rO2Q9oQ9r!z&?oO3S9s!z,u!#7TK[!vB<gp!$\n%9!$}]09!$}]0}!v?+!$}]69!$}],9wQ9!$}]$9wO4S9xO2Q9uQ9!$}]?g!xe%f!#7c,6!#7cm!|V1@!|V<<!|V>31p+030!|V~!|VT!ta$1eO2S9y!|V$y!|V3n!|V4n!|V<e!y:;!up+S9!$]7/S9{!|V3H!y=+|!y=7z!y=-}Q9!+&s$9}O4S9~O2Q9{Q9~!y=>31!#7Zp!yquA!yq<=f9!yq=!uS&!yq~!yqT2p+01fO2S:0Q1UQ:0!yq3o!yq4o!yq<f!yq<!up'S:1!yq0:2!yq3I!yq':3!yq6:1!yq,:4Q:!#Om$:4O4S:5O2Q:2Q:5!yq?2!yqo!#7>E9Wp+02j!#5G,:!#5Gd!zK1C!zK<?f;!zK=4p+0!+,b$!zK~!zKQ4p+01hO2S:6!zK$6!zK231!zK3!s8-!zK3h!zK<!up'S:7!zK18!zK3K!zK+9!zK77!zK-:Q:9!zK%:O4S:;O2Q:8Q:!%or>34!zKi!y`lD!y`<@f<!y`=5!uB%2S:<O2S:=f8!yf~!yfO5p+01iO2S:>!yf$>!yf32!yf42!yf<i!yf<!uv,!$F60:@!yf3L!yf+A!yf7!$F9,:BQ:A!yf%BO4S:CO2Q:@Q:C!yf?5!yfg!#5'Fs!#H@$!#5'+>!#5'[!z@1F!z@<Bf>!z@=7p+036O2O2f:!z:~!z:O7p!'2m$S:D!z:$D!z:34!z:44!z:<k!z:<!up'S:E!z:1F!z:3N!z:+G!z:7E!z:-HQ:G!z:%HO4S:IO2Q:FQ:!%ll>37O3S:J!z=_!yRcG!yR<Cf?!yR=8!u4%2O2f;f7!yR~!yRM8p+01lO2S:K!yR$K!yR35!yR45!yR<l!yR<!up'S:!%ka0:M!yR3O!yR+N!yR7!%kd,:OQ:N!yR%OO4S:PO2Q:MQ:P!yR?8!#4f^!#R{Kg!v#<!#8Z$O2S:Q!v#1R!v#3J!v#+S!v#7Q!v#-TQ:S!v#%TO4S:UO2Q:RQ:U!v#?3!#:5%!#6X,B!#6XR!{{1I!{{<EfA!{{=:p+039!{{$=f9!{{~!{{M:p!'=s$S:V!{{$V!{{37!{{47!{{<n!xz<!up'S:W!xz1X!xz3Q!xz+Y!xz7W!xz-ZQ:Y!xz%ZO4S:[O2Q:XQ:[!xz?:!{{Y!y>ZJ!y><FfB!y>=;!tx%2O2f>f:f6!y>~!y>K;p+01oO2S:\!y>$!#s1238!y>4!s8$S:]!yA8o!yA<!us'S:^!yA1_!yA3R!yA+`!yA7^!yA-aQ:`!yA%aO4S:bO2Q:_Q:b!yA?;O3S:c!yDU!#69E:!u`$6!#4?,F!#4?I!yv1L!yv<HfD!yv==p+03<!yv$@f<f8!yv~!yvK=p!'Bz%:d!yv$d!yv3:!yv4:!#46:21!ys<!up'S:e!ys1f!ys3T!ys+g!ys7e!ys-hQ:g!ys%hO4S:iO2Q:fQ:i!ys?=!#46P!y,QM!y,<IfE!y,=>!tg%2O2fA!#:?%!y,~!y,H>p!'En$S:j!y,$j!y,3;!y,4!s8$S:k!y082!y0<!us'S:l!y01m!y03U!y0+n!y07l!y0-oQ:n!y0%oO4S:pO2Q:mQ:p!y0?>!y0O!#3rFc!|;$!#3r,J!#3r@!yb1O!yb<KfG!yb=@p+03?!yb$Cf?f;f7!yb~!ybI@p!'Jd%:q!yb$q!yb3=!yb4=!#3i;4!y_<!up'S:!$\v0:s!y_3W!y_+t!y_7!$\y,:uQ:t!y_%uO4S:vO2Q:sQ:v!y_?@!y_I!xtHP!xt<LfH!xt=A!tV%2O2fD!#9a'!xt~!xtFAp!'O'%:w!xt$w!xt3>!xt4!s8$S:x!xw85!xw<!us'S:!%Q20:z!xw3X!xw+{!xw7y!xw-|Q:!+jG$:|O4S:}O2Q:zQ:}!xw?A!xwG!#OWJ23!ug<?!vK$O2S:!%OM/S;0!ug3V!ug';1!ug7~!ug,;2Q;!%T=$;2O4S;3O2Q;0Q;3!ug??!x8&!#5J,N!#5J7!{K1R!{K<NfJ!{K=Cp+03!+Pz$FfB!#I$%!{K~!{KFCp!'Sv$S;4Q1UQ;4!{K3@!{K4@!#5A;7!x_<!up'S;5!x_16!x_3Z!x_+7!x_6;5!x_-8Q;!%g;$;8O4S;9O2Q;6Q;9!x_?CO3S;:!{K?!xf?S!xf<OfK!xf=D!tH%2O2fG!#;',!xf~!xfDDp!'Y#%;;!xf$;!xf3A!xf4!s8$S;<!xi88!xi<!us'S;=!xi1>!xi3[!xi+?!xi7=!xi-@Q;!'VD$;@O4S;AO2Q;>Q;A!xi?D!#53>!#5'E;:!{'%!#31+R!#31-!y@1U!y@<QfM!y@=Fp+03E!y@$IfE!#H''!y@~!y@DFp!'\N$S;B!y@$B!y@3C!y@4C!#3$;:!y=<!up'S;C!y=1D!y=3!&Py';E!y=7C!y=-FQ;!vk$Q;FO4S;GO2Q;DQ;G!y=?F!y=9!xR6V!xR<RfN!xR=G!t4%2O2fJ!#8V-!xR~!xRCGp!'`f$S;H!xR$H!xR3D!xR4!s8$S;I!xU8;!xU<!us'S;J!xU1K!xU3^!xU+L!xU7J!xU-MQ;L!xU%MO4S;NO2Q;KQ;N!xU?GO3S;O!xX5!~gGO!u;%!~g,V!~g%!y2-X!y2<TfP!y2=Ip+03H!y2$LfH!#G1+!y2~!y2CIp+02=O2S;P!y2$P!y23F!y24F!~^<=!y/<!up'S;!#lr0;!#lr3`!y/+!#lr6;!#lr,;TQ;!#lr$;TO4S;UO2Q;RQ;!#lr?I!~^1!xA,Y!xA<UfQ!xA=!uT%!xA$M!#7{-!xAu1!xAKJp!'G_$S;V!xA$!#l93G!%#J$!xA-!s8+!$hA$!w`$W!xK2>!xK<!uz'S;X!xK1Y!xK3a!xK+Z!xK7X!xK-[Q;!+~1$;[O4S;\O2Q;YQ;\!xK?JO3f1!xK'!#L7K?!uO<K!s{%2S;!$\_0;!$\_3b!uO+!$\_6;!$\_,;`Q;!$\_$;`O4S;aO2Q;^Q;!$\_>3K!x#%J!#4C,Z!&=T&9<f[!zz<WfS!zz=L!t%%2O2fOfK!#F;+!zzu3!zz045Q9<!u%<XfT!u%=M!u-$!u%$P!#6B-!u%u!'zk,Q9<!|~?Np!'?7%;b!|~$b!|~3Kf5O3S;c!}%0!s;$!}%,5O2S;d!}%2!&_a;!tB$3MO2S;!#i60;!#i63e!zX+!#i66;!#i6,;hQ;!#i6$;hO4S;iO2Q;fQ;!#i6?NO3!,/V$O2S;j!}+NC!uR<O!s~%2S;k!uR1l!uR3f!uR+!%<r6;k!uR-nQ;!%<r$;nO4S;oO2Q;lQ;o!uR?!x,&NO5S;p!}/+1!+>4&pB012t!y0?Mp!'W$$S;q!y0$!#bH3Jf4!#701!s8+!y,%4O2S;r!y,2A!vY<!|,'S;s!vY1t!vY3!&ek';u!vY7s!vY-vQ;u!vY%vO4S;wO2Q;tQ;w!vY?MO3!,?n$!#<S&;cQ;!#B\4!vu,!~m<ZfV!~m=!yA'O2fRfN!#H?+!~mu6!#4p,7f0!xa<Pp!'gQ$S;x!xa$x!xa3Mf7!xa2Nf8!xa/8O2S;y!xa2E!xa<Q!tD$O2S;!$Um0;!$Um3h!xa+!$Um6;!$Um,;}Q;!$Um$;}O4S;~O2Q;{Q;!$Um?QO3!,1~$!x_%!uU+Of9!uU/9O2S<0!uU2F!uU<R!t%%2S<1!uU0<!$QQ3!&er'<!$QQ6<!$QQ,<4Q<!tv%<4O4S<5O2Q<2Q<!$QQ?RO3f9O3!#58M!&h<;3!v6$RO2S<6!uK17!uK3j!uK+8!uK76!uK-9Q<!&Cx$<9O4S<:O2Q<7Q<:!uK?!&h?$3R!%6J0!}>8^fZ!}>=!uG'O2fV!}@/!}>u:!}>3!y}'Qf;!y}/<O2S<;!y}2I!wX<Up+03TO2S<<!wX1=!wX3l!wX+>!wX7<!wX-?Q<>!wX%?O4S<@O2Q<=Q<@!wX?UO3!,23&!uA'=O2S<A!uA2J!uA<V!sm%2S<B!uA1C!uA3m!uA+D!uA7B!uA-EQ<D!uA%EO4S<FO2Q<CQ<F!uA?VO3f=!%LkG!uI%K!uI<W!su%2S<G!uI1H!uI3!&hw'<I!uI7G!uI-JQ<I!uI%JO4S<KO2Q<HQ<K!uI?W!|>%V!|>Fbf^!|>=!uG'O2fZ!|@/!|>u>!|>21T!y_2!&eT;3Yp+03XO2S<!$EW0<!$EW220!w<+!$EW6<!$EW,<OQ<!$EW$<OO4S<PO2Q<MQ<!$EW?YO3f@O3!u#&N!u#<Z!sS%2S<!#Vc0<!#Vc221!u#+!#Vc6<!#Vc,<TQ<!#Vc$<TO4S<UO2Q<RQ<!#Vc?ZO3S<VQ10g03@OS<Wp!%4C-3[f0p+03Og03B=!sA%+03[p+02O!uS<[!t#%2S<!#Sk0<!#Sk222!uS+!#Sk6<!#Sk,<[Q<!#Sk$<[O4S<\O2Q<YQ<!#Sk;S<]g03CmQ<]O!+]C$!&a|$!+bI7p+02Q!'C+$3]!+mF,!&bT%!&eI$;!&6>%!sh<S!sh&_!+c6<3c!%7?&!+b4&p!+KY$S<^p+025!+c20<^Q!+jf$!+WK1p!#v&%<_!t,/!+Wh&!su$!u6$!+vJ0+03cf6!%[U&3!-[|&f!+aI/<_!ts$!tA88O2Q3gO3Q!+a=Dp+02:!+a@4!ur$7!sx,9O2Q<`!+a>+!s:$f!+Yq%!s5%:f7O!+aD'p+02;f8!#TH$39f!+x0$!u]4ff9!u]0!+_]+p+02<!+_`6p!#b;$!+_c1!}4$FQ11f:O2S<a!vs8hf;!t<-i2x3Hg!+\Z$xi2y2Hh!s2$y!tU$1!tG8<O2S<bQ<b!tJ-!t_%!tM'9!&OD'!sB'>O!%>;0G!yp+0!sH&WO1!#Gs$6!s{0WO1Q!u@$!st/XO!+&T5!te$!zp,!%?H+3gO2S<dp+02L!t++<d!tS$!s4&!sQ+hO2S<e!t$&!uE'>O2S<f!vl8l!-a>$!za7DQ<eQ<c!t25iO2!t#&=O2S<!za'D!~S$D!%pK&1!zW&3k!zW2P!zW/!sx%jO2Q<f!zW'!s:&f>!tI&!s5$kf?!zW'!s7%lf@!'%S&fA!t@$!uS4ofB!zW3P!wN$!sg$m!&|,43nO!'<R&!ss340!,%O/!z/'z2g!%DZ$z!sq3mO2S<hQ<hO3!&K`~!&K`58}Q7j!&PW,8|!&JeR8wf1O2Q8~!%`88h!v4,4p+043O2O1S<i!%fW$<ip+01E!&J`B!tB$xfAf1f5O7!vP$!&v`${2H!%q=${!sI$J!&DG'!+4u&0!x:&In2002!yp%00010!|c0!zV$!y&5kf>!{W4!}$%Q<cO1f0!'CA$Q<gO!&\+&I!s+$x!s+'0!s+'yf9f1f5f6O8p+02<!&Jn'!u/W!#:^7!u99bf5!u9;3!u9,!#9$&!u>3y!u8/!zy%!s+$1O6O6Q!-nh/0!%m:+!%r:'3[!&L4$!#I3Cf2p+03\!#G8Ehfd!#G8098f`f\fXfT!#fK$!#F|t!'Ls/!uu$Lg03E_S<jQ9Jf!}w$[fCfgfcf_f[fWfS!#j%$p+03Qg03G^!w\&9JQ1!-cO-!s/$!%[H1<k!#4x%!sU$9J!&Lz$!s4$O2O3f!&v0$DQ1E!vQ$p!%]i%<lQ!%P~53\!%P~/3OQ1E!#G$%P!#DS;\!x$&S<mO!#C=/n!#DS23O!#DS&o!#DS6m!#DS,pQ<!,N4$<pO4S<qO2Q<nQ<q!#DS<r!u6%3!uX&g03H!|I$PQ!sA&!s?%4!#;+'1Ef1!sS&!uw,[O2O3ep+03Nf2f3g03IhS<sQ1S!#_a8\p!'=y%<tQ1UQ<t!#_a-S<up+03YfCQ!-s:&!xR$O!t9$Hf;f7g03KVS<v!#M4$<uQ1]g03MEg03Me!sY0!x\%wg03OK!|,%!wB'Yp!'1$&!#f^$p+022O7Q1!'&o&<t!%pP+!tr$1jQ19O1S<xO2S<y!-3;8<y!-/@-<!$I9$!z$%2vQ<tQ<xO!-+E$O!#zu+!&[c$!v9$]p!'GI$S<z!tM0z!s_$S<{!tE:{!tE0z!tE2z!tE1!wS%g03QBS<|!wg/f1f0O4S<}!x#9!'$m$O2S<~!td$~!x#/O!+7@%!+bY-=!%sa%i2|2h!'&E$|i2}2l!-$D$}f0!ut0_p!';P%!uq/~!uq%=1!uq9=1!uq0~!uq2~!uq3!s~'!t@%ap!'<R%=2!t5&3!t5:3!t5/=2!t51!sd&!t5&!vR&!vy%!vj;d!#EN$2S=4Q1UQ=4!vj2=!%w<-|!vM0!u3'c!#FN$2S=5!tM%!-:f:=4!sF&!u8-4!u824!u8Tgp!&Z[%=6!t3$6!u82!&}V$!s^5!&4M&S=7!s^$7!s^'!zD+2f1O4S=8O3!tQ&=8!~z%=9Q1cf!u_0S=:!#|M%!t74ip!&?Z$S=;!t7$;!t743f2O4S=!,0K%!sh5jp!&Wj%==!sh$=!sh&S=>!sW%f1!ss,6f5O4S=?!{o%6!ts/!%}>%=@!ty+=>!s_,4f3O4S=A!tT;kp!%{X%=B!tT$B!u>45f4O4S=C!#Ip$9MQ12!sn$!%n|%Q12f0f0i2~1p!'Pn%~0!'Pn%L12!&~=$7S=D!tH3lp!'2H%=E!tH$E!tH$S=FO4Q=?!#J>'2Q=Ff5!tK@1!tF?G!tF3mp!'10%=H!tF$H!uh47f6O4S=If!&x`+=H!#qh$C!sn,np!'0x$f8!#Kr'!sA'op!'0`$f9!&g?'!s?$40p!'/9%=J!s;$!sZ%!}&&41p!',V$!t_$f:O3S=K!',:$!zR0L!#D4,L!sj,=J!s^%9!t]$=K!tG'!t+'2p!%P,$!sL$!s@$cf!-J5/!sw%S=M!'7:1!s`$41O2O1S=NQ12Q5!'Av&5nf1!''C$p+02KO1!~}%d!ze$!tI,5p+02iO2S=O!xS&P!{$212Si304MSKRpB113!uT%K!#:a+=NO2Q1hQ=N!-n6'!tP&!tv,3!t{$O2O!tb-J!tb/!wQ/4p+02hO2S=Q!wQ&!|'/=OQ=PO4S=R!y,,0f>O4S=S!uS26p!%v&%=T!uS&U!uS4Zi313l!%n$$31!t;4Q!x-$Q!zG3Q=Qf=O4!u/+=P!tx7TQ=U!s[0Tf0!s[$!ts/7p!%il$!xk%!tm623hi!tm%!t0'=RQ=R!#R-C!tC&!'~j3!&}H,!+oW'=V!&77`!&v2&!&7:$<x!+Ro&7h!&|=P!sn1!w;$3S=W!sq0!&|FH!ut&!w0$f0!ta$!&w:'Uf1!x~&Xf2O!&w74A!}4/!wm&;p+02oO2fG!#SXGZf>f4!%yD'Zf>f5f:!s4&S!x;$0!#3|&3!,Ec$p+01[O8f;f0O6i332H2pB213!#K&${f:!#R6<!#R@C~!#R@+9M!#:a%0Q=C!#:R$5!#:R4!sd$~Q=AO1S=Y!#R%$9MQ=C!#3q$Z!#R#&!'MX'!#=G%<Q9OO3Q7n!'9M$!s~-f!+8k+!'I{,S=[n!+cq3!sI,!{\%!s+$!uG%\i342BC!s8$4!'K+'1!sf&!'K+1i352B!s2$35!sR?212IS=\!'/HQ5_!'/5;!|q&2f2!+y;,!|}-!|za!'-6$7O2S=]!|#$]Q!',T$!'7R+[O1S=!-jr$!'/PfEQ5AQ=]!'/@SA!'/@+!tj&\!tb-!'/H]2Q60f1Q!uY$!s7$!&@6%c!'/J'!';e0!~=2!s+$Bf0!/Dt$4]!zf,p,2LOp,3CLO!&@<BQ!,0+0]O2eS=_O6O:g03QYS=`Q1SQ!#R5'!/F0&p+03Gf;f7Q!#R$+!sB%60Q1]!s1$O2S=aQ!zPK!#8/2!#7rbE!#6l/S=b!x_+=b!#6zQf0f1O2S=c!wj%2O2S=d!#6m6!ux%!wM-!wH$!#6gAS=e!w5&SKS=fQ!/Ia$!w6'+03Fg03UFS=gQ1_!wP,!#VJ%WIS=!va%aQ1cQ<z!'<W$hf0Q!#T%$3M!#T[$S=iQ!/Jy4!#Kr$j!uC-OQ4eQ12Q=ig03Wd!sW5p!'h{&!&2I$!#A&-3^!sC$!#D+%aQ7i!'7W'!%aJ$S=!,X'$B!'FB;!y-g!#i?8=b!&KoAhQ5dQ=W!~6'7S=l!yJ,l!yJQaQ=c!+Ap$=!-4A'=d!v+%=XO!#=E9f6Q=5f5!'5EC6og03Y]S=m!#~10^!wb'3RO5O6O8i362HxpB0136!to$OQ7oO4g03[FS=n!yg%O2eO7O6OG!x3&!#`m&Q!t,3!s?%p+03PO5O6i373TR!tb$37i383st!s3%8!$0[E<V!{-$!#fOEefa!$-a<!$&k&O2f]fYfUfQ!$X/$!#fct!+=?/ei393MR5!vx$9i3:3MI!s3%:!#=911!#=e4;2WM!sR$;!sRE<2MU!sR$<!sRCf\!#B8$!+}2-1!s~<=2m!t~%=!s~7!&g`$!sR%!s+$k!sLHl!sLHm!sLHn!sLHo!sLHp!sLCi3>4a1'!#Ke$>!szHr!sLHs!sLHtQ9<Q!&Mf~!&Mf-9[O3Q!&7st!s-&tf0!'vRMV!#my57!$>N0=!&&^/!'Xm$kO2S=!&&[67!$>K,=qQ=!&&[$=qO4S=rO2Q=oQ=!&&[?bO3p+02a!$]X,!$SO,112teO6O8Q!&h+,!&x^$1iO6i3?3SCYpB213?pB212i!s+$!xS%iQ!&dE'!'?f$5Q7qQ8>!'>95!&mE-!'=pT89Q!';^@=sQ!'0JL!';J=8SQ!'95>=t!'-I'!sm&=t!&|L6=up!&|L'=u!wN%]Q=sp!'-MB!'%,'T!'Wh%!'E6$8!+$J$4Q8kQ8t!#`u$JQ8Dp!#f7$Q!&n\$QQ!'8X%!s=%!&n\I!sk&!tR-GO7S=veQ=v!,oL$i!&qx0!#R2'!xy%ai3@4SCNZpB013@f!'cz&12u01!vY%71112Ui3A3s!,<=$3!#JY$V!s+$W!s+$Xf8f0!%vp$O9!t#$!z4$2I!u:4!+BF>MO!+9P5!$0Y$6!wM%RO3!#c0$w!sO-!}p$!$Ri;!+-F%O2S=!'cQ0=y!~#0!$U='=z!~#6=x!~#-{Q=!#rr$={O4S=|O2Q=yQ=|!~#?R!~#%QO4S=!%8|2!+9]a!+D>$p,!&sw<Q!{I$!+?a'!&`A+P!uL$!&`A$!vK$!+HN$!#@;+!#@/M!&`A6O!#@2+S=~O7!zQ%!+LE&6p!#4$$1C!xQ$!tx%3S>!#~o$!#IN$!$44+6y!+7&-!sh&!+A-%VO2!sq%7!/q8$!+B]$!+2^?!+?X$!&Q\&R!+2O9TO2S>1!+2O@>1!+Jx/!th'p!'+m&U!tk'!'Q'$!s@%V!u,&S>!'r}/79!'cZ&f0Q5MQ3!'q+&>!'pi+!th%W!s'$!'bn&!s>,!t#&3!tV0!sS&!'cH-Q6s!tV/Q4[!sg'O2!'UX$=!u#&!'n=$!'S+%Q4eQ7n!'S#6Q7oQ79!'Rz'!'Rp%!~k'0!s+'!#3=07f0!%u1%1O:!s:$IQ1OQ>0O1S>3eQ>3f5f7!$3{%3b!#L$$Hp!&v='!#nb$`!{P+T!s<%8p+02H!#6i$aQ1b!sA$f8!#Le$!#~c+!&z:&!sA$S>4O1S>5!#k<$>5!/a^9!sL%!&pB%>6!/Zr0>4O!/U%0!s7%!-yw+!t6$7!+1z'!#o0$s!sM&sQ!sA4u!sA&u!sA5w!sA&w!sA+!#qF+!uc'y!tD+!$}R+O!$}Z-!v8$Uf9!v8;!sA$S>8O1S>9!uj&9!v8;!sL$:!sL&:!v828!v838!v81!t6$;!v858!v8&;!v858!v8&;!v858!v8&;!v84!uc&y!tD+!v83!#D[F!#::%<a!|{&f:!#PF0!#7V?!#:/$!#7V>UO!#7V%!+9{$!#7V+T!#7V,!#8E%+02L!#7VkS!$XE2!y6$Wf;!y6;Xf<O2S><O1S>=!xh&=!y6;!sL$!,|\%>>!y62<!y63<!y61!t6$?!y65!-`U%!sA4u!sA&u!sA5w!sA&w!sA+!y6-!uH$!y6+<!y66!v#8Yf=O2S>@O1S>A!uY&A!v#;!sL$B!sL&B!v#2@!v#3@!v#1!t6$C!v#5@!v#&C!v#5@!v#&C!v#5@!v#&C!v#4!uH$!v#+=O!/rXB!|5>fp+02ZO3f>!|5N!'DH%!|5>YO2S>D!|8%!'5E$!|8,X!|8-!}#&!|^$!|8kW!|83!y$4[!02b%>E!xW&E!x}:!sU%\f@O2S>FO1S>!/y-%>G!y12!/x`2>!/x`1!sh$H!y15!/x`%!sA4u!sA&u!sA5w!sA&w!sA+!y1-!tz$!y1+@!y14!uW8]fAO2S>IO1S>!/w3%>J!uW2I!uW3I!uW1!sh$K!uW5I!uW&K!uW5I!uW&K!uW5I!uW&K!uW4!tz$!uW+AO!/t$@!{`=!#L'$B!za%^O3fB!#P=1f0!vH6_f!#x^$>!-&,%>!/y{1!sL%`fDO2S>M!vQ3M!vQ1!sK$N!vQ5M!vQ&N!vQ5M!vQ&N!vQ5M!vQ&N!vQ4!t]$!vQ+D!vQ2!u//afEO2S>O!u/3!s7$r!tv3!s<$t!tq3!s<$v!tl3!s<$x!tg2!t=$Q!05--!x/TF!#Z''fF!#4pM!'nq$!#4p>aO!#>#%!&yz$!#4m+`!#4m,!&z&-!#4mj_!#4m2!wc'cf!+q[%!w`-!s@%dfHO2S>P!yu1!s:$Q!yu5P!yu&Q!yu5P!yu&Q!yu5P!yu&Q!yu4!tL$!yu+H!yu/!tz6efIO2S>RO1Q!02M3!s<%!02E2!s<%!02=2!s<%D!tZ2!t+$Q!02++!yfTJ!xc%fO3fJ!yfN!+I:$!yf?e!yf'!'<e$!yf,d!yf-!zU&!':8%!yfic!yf3!wV1gf!+oV%!yO,!s7$!wa2!sS%hfLO2S>SO!+Pw-!s:%!0,,4!sM%uQ!sA4w!sA&w!sA+!x0-!t1$!yd+LO!/uU:p+02ifMO2S>UO1Q!01/3!s<%!01#2!s<%P!tB2!sn$Q!00n&!yJTN!xG%jO3fN!yJNf!y,$!yJ?i!yJ'd!x7&!yJ'h!yJ-!z9&!yp$!yJkg!yJ6!w>-kfO!yJ%!xr,O!yJ4!$a'%2lfPO2S>!0-u%!sV'!s:$W!y/5!0-~%!sA'!wk-!sn$!y/+PO!/vi8p+02mfQO2S>XO1Q!00/3!s<%Y!t&2!sX$Q!0/v$!xmTR!wj%nO3fR!xmNj!xP$!xm?m!xm'h!wZ&!xm'l!xm-!y\&!y;$!xmkk!xm9!v~'of!-{F%!x=,S!xm4w!sS%30!0/t&!/ti+!-{^%!wH/!sM%!xL+TO!/x&6p+031fU!su$!0/D/!s?+Q2`!%0mH!x/0V!w+$32O3fV!x/N!&~q$!x/>3!-V{&!'0v%!x/+3!'o6-!xv&!xU$!x/ko!x/9!vc'3fW!wZ3W!wZ64fX!wZ-XO!+Io+:<Q1!|7U!'tW$36O3fZO5S>Y!w1K!&kU%!w1-98!ve$!ub&!vu'4!vu-!wd&!wC$!vuj33!$kC4Q!'N\D!u{1Y!u{%5O3fY!z'M!&uB%!ux-:=p!'#1'!ux,3!ux-m!z8,!uxl2!#mL,>ZQ9;Q1S!$#uN!$#H05!umD!&[u$p!|r6+03;!0-&%!&BB&!&Rx'!yD'!uj\!t3$<kO2S>[!$1L'!%ghE9DQ1UQ9DQ9BO2S>\O4S>]!$_x$>^p!&IB-!&I34!y<0!#~h$3;!%wi=!$&M=S>_!s1$!'HI7!},,!'HI,>Zg03]6!sP%!&gI&!tQ$4p!-dJ&L!wn%!w+&!+es$[p,2SCfep+01Kff!zzI!zw,!zefp!'HT'Yf]fXfRfMp+02bO]Q9<Q>_!zYZ6!zYD!&\|$!zY:<f`!zY34!z^-!zY]!zN9S>`!zQ+!z#%9!%nc39!%nc6!z30`!z3%<O3S>a!z6,S>b!z9K!#8aS\!tA%8O3f!$%a,!'@pK!wz18!wzD!&X{$!wz:>fb!wz36p!&p='!wzt!ww2!&H='!&H-4!vP0b!vP%>!~xQ!vgQ9!vgD!&VI$!vg:?!0:Z%5!vg,7!vl-!vg~!z}$!{`4<!{`D!+%d$3?!vsO!{RF>af`!{<-!'8IA!wJ1;!wJD!&Sx$!wJ:Afe!wJ$7!wJ,9p!#4d-!wJ~!&Cp,!&Ca4!w>0e!w>%A!w>I!vVH<!vVD!&QF$!vV:Bff!vV$!&Gu&!#3;+!v[$!vV~!z?$!zz4?!zzDf!vb%B!vbG!#7FSd!t'%@O3fd!{0-!'228!wO1>!wOD!&O6$!wO:D!0>Q%!&Cy&!{R$!#4$-!wO~!&=d,!&=U4!v>0!+2T$3DO3S>c!wF?!vH??!vHD!&L_$!vH:E!0A$$!&A['!~y,!vM$!vH~!z6$!zq4B!zqDi!vT%E!zq?!#6]Fcfh!zS-!''Z/!w$1A!w$D!&H?$!w$:Gf!'aW$!&?C&!&NP'!w2%!w$~p!&9B-!&934!vt0k!vt%G!&<~KB!v4D!&Eb$!v4:H!0DQ%!&<}&!~0,!v9$!v4~!yS$!z64E!z6Dl!v@%HO3S>df!&:iV>df!$J5,!&{3&!vr-D!vrD!&C?$!vr:Jf!'Wx$!&:e&!zS$!~_/!vr~03G!vr4G!vrDn!vr%J!&8T:E!v/D!&@q$!v/:Kfo!v/$!&8S&!}a,!v4$!v/h1!v/<H!&7~3!s8+!&7t-!v/0!,[:$3K!&68R!sk0p!sk%LO3fp!z--!&tz%!vw$G!vwD!&>a$!vw:Mfq!vw$!&4P&!zS$!~Q/!vwf!&4S9!u'@J!u0%!u'9Nfr!u'$!&4R&!|],!u0$!u'h!&4U7!x}%Lf5O3S>e!y$0L!&3}&!&3s-!x;&5Vp!&/\$!&20'>f!x|Vt!x|%PO3ftO5S>g!y#+!&0I8!t|%K!&/q3!s8+!&/g-!ty'Xp!&4'%!&,|/>eQ>f!#\24g!#c?K!&;Y$!x>:P!0O6%!&,{&!zn$!~q/!x>f!&,~5!v>%N!&,N3O!&,N&!&,D-!wP0v!wP%R!&'`9P!&'`&!&'V-!sg0w!sg%S!&%rN!sg0x!sg%TO3fx!#gfMP!uV$!wM:Tfx!wM$!&$2&!w},!}G$!wMh!&$5;R!&$5&!&$'-!ui&!%}Q$V!%~@-!%~6-!v70{!v7%W!%|RL!t3'!{`$XO3f|!voNT!x5$!vo:Xf|!vo$!%zc&!wG,+03N!voi!%zf>!v70~!v7%Z!%y&%!%vz3!v#,]!s6$O3S>hp!%w5%^k!sT%!sO$3]!,'r$!%^i,Q>h!%^j51AO2!#s$Up!0>Y$S>ip+03]O3!s7%!w[M!%}7$!w[-98!%]V-U!x#0!wJfC!wJ/pB012LQ<jQ<k!vr,ap!%[@$S>j!v7$!x|%!z1$W!&$u&!te-!&7G'g03`!%_Q&<kQ!%_0,<k!%_0-<kO2O3S>k!%_3'5L!s+$!$|?+cO2S>lQ3aQ<!'y100Q!%_M,>i!%_C&Q!,Jz1!sz'!sK$!%`:%!/rG$O2!sv2!sk+4!$Zw&aO2Q>lg03a!w'$c!%zS$EQ>j!sh&g03aZp!%^B'Q3a!s?%4O6fxf1f2Q!%]x$!#7[$YfB!%]E8:f6!%2>'>^Q1]Q<w!#qL%!%Sd'>^!%S4->]Q=8O3Q=9Q!%R9,>]Q!%Q],>]Q!%PZ,>]Q!%PK,>]Q!%Oo0=D!s:$!%Nm->\!%Nm0=G!sI$!%Md-9D!%Md,9D!%MX/9D!%ML,9D!uF$!s~':O3S>mQ!%Lp7>\!%Lh%>m!sc&>\Q!%L:33!|u$h!$Eg$nQ!%L:<B!%L:1>\!%NC/>!%\S$Sp!%Ks7>!1SW%>n!%Ks;3j!t\$O2O!tC-A!%Ks4!ux+!wD&SO3Q!tK&!$oL$1!sC,!#w:,!%JV/>\!sj0!sM/!%JH$!sw0!sP->]!%t~F!-pT+!-xy5!/<i$3cNS>p!s1%d7!tJ$BO2S>q!-xc,>rO!,I7;!%3\[!%9{@!-wh$VO2!%Jd0!,C194O6!/8\\<Q8{!%KgQ!s+/!%BS'!+Ji45!s+1!s>+!-E5$!s$<S>sO2S>t!t&&9A!#6R$ug03d`S>v!tE,!wq%wQ5EO3O3Q>w!%N41!%BAOCi3B4__p2!z&$B!yU0!|N%4Vf1!-vo&af4!%7M$!+Z&%!%R1%!s%$>s!u'$S>xQ68Q9B!01e%9BO2f!0/s'!%Bu9C!}n$Bf!%gI%!#7=%Q4Y!%C'/scf4p,2SC!%M%%!%8@<>o!$rj$!%NOH3gp!%5r%!/x<$R!%NO&p!%NIf1!%NI0=YQ!%M`5=[n21!%M$GS>yQ!%EH$Q!%EC$!#:3'!%EC0!#:'0!sB%=aQ>yQ!%Aw$Q!%Ar1Bp+03FQ!%Am$!sz+!sm$!%Ah-9D!%Ah+>!,7:$>zQ!%AI7>zg03eCp,!%AI2!%@XI!/-G9>p!s+$qQ4{!#4Y%!#4V'!sX2tQ!#4r5!#4t~!#4t$b!tn$uQ!}j%>wQ7hO3O3S>{!+fY/!,UzL>{!~C$!%BH'!#5JZ!,Q}D!#6r,!%D&D!+kF'!/Fua>t!v6[t!#7/9!#6{&3v!#6d4|!%QC-!#6&KQ!#5h-1UQ!#5;'1!{i%}f!%Jf->}Q9B!#Wg+90!%FH$!#63&!sk$>s!/-B%f2!#6<%!ti$2!#6$<f0!#5Z$6f5!#5\$4!#5\A!}h&@!%^A$h!+TD$9@!t7+eO!%@c$!%Fj-Q!%Fe$>^!%Fe61AO2fWO6i3C3TRNpB213!%Z5$9p!%CT0!#4l$!%B$3p!%CN0!sL?!%CH'1!sL:fH!%CH;0!sx8!%CB20!%B$G0!%B$G0!%B$G!sL8!%Ax30!%A+g!$@52>`O3Q!$5]L!s-&!%@/K!#UE/[!#UE$7O3f!,$&,!%>ZB34!s]$2>O6i3D6ECONCn!v@$Di3E3_H!zl%E!yUCi3F3_H4!sS$F!sSEG3_H3!sS$G!sSEH3_H!#<w$H!sSEI3_H1!sS$I!%FW6!sS1J3_!/Ih$3J!sSC!s+$\!syEK3MS!v_%K!sS?212Pi3L3GMn!~0$Li3M2NE!s2$M!xj4!%;i=79O1Q=wQ!%99R!%6z,!%>M9!%=F$a!t[O5w!zK&3O2S>~!#Z|'2NO2!#OL$!%=b2>~p!-Xf%3O!-P43!&u0;!-DW%O2S?!-?v0?!-?v0!&wY'?!-?v6?!-?v,?3Q?!#92$?3O4S?4O2Q?1Q?!-?v?!&nG$2N!-P4r!-OB%!#bB5!$[%&!0]G&!%=4%!$[%+!0]G,!-hV%p+02E!#^5]!$Ux0!0]{/!yV%!%7e/!s+$0!%Iq$!%<F&!wy%!s'$I!$V>$!%;b&!%<M,!s9%!%<E@!sK+!%<J,77!z_S!sk'!zZ'L!zZ2p!%0S'!zP5!&y#;!sX'2S?!'N80?!'N8/fc!zP+!'N56?!'N5,?8Q?!'N5$?8O4S?9O2Q?6Q?!'N5>2M!zP%L!zPs!%D3'!zP<L!zP'!z4%!zP,K!zP-!-_d%+02C!zPlJ!#j-1!#b^$!y9'2O!&'[&!ze0!&Sh&!%L?%P01!&[Z%p+029!%cc%Xi3N2o0pB213!-%/$Sp!#PR+SQ!%B,%U!%F1%!#F''!s=%V!s=&OQ6W!&K;&S?:!s7$YO!%DC'Z!-?T$?;!%Bb%?;!sH$\!sY'g03g!#Bu%!-k~93O1ypB013O!tf$O!tX&?:pB1!s;$112OQ6`!s~$aO1!#^O%5gQ!#kpF!xl,O5S?<!yHL!-e?'!#kY+p!-rF'!y4,G!y4-!-r7$p+02?!y4lF!#kp5!$_aCp!-n\+!$fUL!{=+!|115g!{}%!/^B$!uo,F!uo-!uj&+02>!uolE!uo,S?=!$_XP!#F=$4!~t^!#5g,O2!$Ji$!|o%!~`i!#qA+p!~`2!#\#$!$]z>?>!s1$!$]z7!{F,!$]z,?=g03g]!sP%!y0'!u>$Gf{f^!v>%!#<X&6p+01nf8f]f9f7!y@Ip!y5+p!x{ep!$]n'!w6$5OYQ9<Q?>!xgN!$e5C!-qH=!-t;,!xg1!-q4h!xg1!-q4,S??!xjC!#5BH!-yA%!$\BP!vV%7!vVD!%Yc$!vV:!%IP$!vV3!#46$!v`%!vVkM!|?G!ufE!$^vC!%KR+!uf7!%B]$!uf$4!uf,I!uk-!ufkN!ufE!y3I!#K=%!$Z9G!vB%:!vBD!-rq<!-ud,O2!$R,$!vB%!-rZh!vB1P!vB?!uU<!$\\C!-dc+!uU7!-k2'!$\_$!uU&L!uZ-!uUkQ!uU=!xiI!wP&!$Wr>!v1%=!v1D!%UD<!%LR'!v1$9f5!v1'!%U0h!v11S!v17!uD3!$Z+C!,\?+!uD7!,;+$!uD$!$Z/$!uD$O!uI-!uDkT!uD5!xGI!tq&!$Uf5!ux%@!uxD!-mz<!%C+'!ux$!+&K$!ux$!-mfh!ux1!-mf-!$G\I!%SX=!,_n,S?@!$Wk/!%SDi!u41!%SD,!#Bx6!x%8!,a7%5S?A!#C>5!$-s$>D!#LU6!sW,!vAD!,C/'!$8j,!$Wa+!{e'!~0&!v&iX!$8m:p!%Ir/!th&+02U!wd;+02OQ>!s^$!#3I-!#?>1!#Bx'OGQ?@p+01cO6fA!#lY+!|^%f!#kk~!#kk~!#kk+!#LH&!#D\D!s-&!#kRIp!#]w+!#kAA5hp+01Q!$$d%!#VO/!#e^9S!#e^Q!/MS$5lQ5zQ5}!#]X-fv!#]U55!%{J0?B!#]F/Y!#]F'C!#]F55!%{J,?DQ?C!#]F$DO4S?EO2Q?BQ?E!#]F>C!#]F$B!#]F3!/bo2!#]WB6>O7e!/Vj%CfvO2!$+g'!&#WM!/HU&@!&+l$!th$!,yw25iO5O2S?!0it%!/Vz5!#aF$!04b&S?GO1S?H!#bN+A!#bN%!/P+'?H!&$r5M!v=&!/Cv3!t#&4S?I!/P+Au!x\6?!'I-0?J!x\,?F!xX&K!#bx6!'I#,?LQ?!1rc$?LO4S?MO2Q?JQ?M!xX?B!xX%A!xX4?I!xXQ!/W\,!/W;&!#bj2A!#bj&!/W@$!#Yk+@!#Yk,!#`y$p+028!/W\7?!#Pk-NO7eQ1p!u}$f2!&0W5!0ab<!#U0,!0ab,!sx$i3P2H!&D~$P!s+$0i3Q3EMb!s3$Qi3R4AI1R!s4$RpB013Ji3S4SCR!#tc$Sf!#ueA!s+$!#tcET3LI!sy%T!#tcA!sy%8!s+$9!s+$:f?f1f5f7f6O9f]!'1JX10!'1J;43!1#yO!0o4-!0p:7!0zq$!yK41j!yK&!1-4%!yK+1i!yK,1!&a7+a!0wX7h!#=P01!w&'2Q3~!'3/2!'7l$!vt'212:!vz/!xIH!&HXC!s+$!&HR7!#<5&2127i3U4H!1Gk%3U!sZ$5!tN7!sZ1V3UNK!sY$Vi3W3SC!yX%W!u0Ci3X3AI!{6%X!zZEY3GMg!sS$Y!sSEZ3H!2%N$3Z!sSE[4Hmem!sT$[!vgH3!vg?!sL+4!w5C!t@$!{u%\!vKE\2G!#AD$!sR+!&La<]2G!$29$]!utE^4Gpos!sT$^!~SCi3_5ECON!t'%_i3`3EFB!s3$`!u8Ea3ES!s`%a!sSEb3EL!uf%b!sSEc2E!&Pu$c!sREd3MWY!sS$d!v;Ee3RF!sS%e!sSEf3RA!sS%f!sSEg3MS!sS%g!w<BPi3h3PE!sS%hi3i3ST!s3%ii3j3FR!s3%ji3k3MI!s3%ki3l3M!s@&l!tB$!#uN%i3m2H!vK%mi3n2G!s2%ni3o2HA!s2$oi3p2T!}O%pi3q4junk!s4$qi3r2a!zw%ri3s2a6!s2$si3t2a!$2A$ti3u2a2!s2$u!tB$qi3v2t!#3\$vi3w2t!u|$3wi3x2m!tr%!'AM$Ki3y2g!sb%yi3z3st!sE%zo").
Qed.

(* [comment removed for export] *)
Definition rnclosed (stX : mstate) (P : aptr -> Prop) : Prop :=
  forall q, P q -> gmf st sc q /\ exists t, m_next (get_meta_rec stX q) = Some t /\ P t.

Lemma rm_block : forall stX g1 mX (P : aptr -> Prop) (t0 t1 a1' a2 a3 a4 a5 a6 a7 : word) (junk : list byte),
  ta_rel sc st stX -> active stX sc = Some g1 -> rnclosed stX P -> P g1 ->
  rmrep stX mX -> mem_inv psegs mX -> rw_cells psegs mX (spv + -144) (FRM junk) -> stk psegs mX lo (spv + -144) ->
  rpres_except (rta_fp st lo spv) m mX ->
  rimplT o (ta_m sc K bail stX g1) s Q
    (MS (RR t0 t1 (Z_to_bv 64 (conc st g1)) a1' a2 a3 a4 a5 a6 a7) F (Z_to_bv 64 0x1a210) fc None mX (seg_rom psegs)).
Proof.
  intros until junk. intros TR HA NC P1 MRX MIX FRX STX PEX.
  destruct (NC g1 P1) as (GM & mn & GN1 & Pmn).
  destruct (gmf_geom st stX sc g1 TR GM) as (MSX & RAX & RFX & MWX & EM & ELI & ESC & EFB & ECONC).
  pose proof (rmeta_slot_bounds stX mX g1 MRX MSX) as (Gpos & GC & GI & _ & _).
  destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & Hgh & GMg & AIR & SC0 & UNK).
  pose proof (gmf_mw _ _ _ GM) as (LI0 & FB0 & SCR0 & _).
  unfold ta_m, RR.
  set (f := m_freed (get_meta_rec stX g1)).
  destruct ((f =? mask_upto (m_last_idx (get_meta_rec stX g1))) && negb (m_freeable (get_meta_rec stX g1) =? 0)) eqn:FSK.
  - (* [comment removed for export] *)
    pose proof FSK as FSK'. apply andb_prop in FSK'. destruct FSK' as [FE FB]. apply Z.eqb_eq in FE. apply Bool.negb_true_iff in FB. apply Z.eqb_neq in FB.
    rewrite GN1.
    destruct (NC mn Pmn) as (GMn & mn2 & GN2 & Pmn2).
    destruct (gmf_geom st stX sc mn TR GMn) as (MSn & RAn & RFn & MWn & EMn & _ & _ & _ & ECONCn).
    rewrite <- ECONC. riprefixT. eapply evt_mono.
    { eapply (rm_skip_walk stX mX g1 sc MRX MSX SC RFX MWX); [exact FSK| exact GN1| exact MSn| exact RFn| exact MIX]. }
    cbv beta. intros ms' (a1'' & a2' & m5 & -> & MU & WM & MI5 & MR5).
    assert (TRN : ta_rel sc st (set_active sc (Some mn) stX)) by (eapply ta_rel_trans; [exact TR| apply ta_rel_set_active]).
    rewrite ECONCn.
    eapply (ract_block (set_active sc (Some mn) stX) mn (m_freed (get_meta_rec stX mn)) m5); try eassumption.
    + rewrite active_set_active, Z.eqb_refl. reflexivity.
    + reflexivity.
    + intros q Hq. rewrite rec_set_active in Hq. rewrite GN2 in Hq. inversion Hq; subst q. exact (proj1 (NC _ Pmn2)).
    + rewrite rec_set_active, GN2. discriminate.
    + eapply rw_cells_transport; [exact FRX| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply stk_transport_disjoint; [exact STX| exact MU| exact WM|]. apply disjoint_high; [|lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply rpres_except_trans; [exact PEX|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
      cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply rta_fp_ctx. unfold RCTX in *. atop_facts. lia.
  - (* [comment removed for export] *)
    rewrite <- ECONC. riprefixT. eapply evt_mono.
    { eapply (rm_act_walk stX mX g1 sc MRX MSX RFX MWX); [exact FSK| exact MIX]. }
    cbv beta. intros ms' (a1'' & a2' & ->). rewrite ECONC.
    eapply (ract_block stX g1 f mX); try eassumption.
    + reflexivity.
    + intros q Hq. rewrite GN1 in Hq. inversion Hq; subst q. exact (proj1 (NC _ Pmn)).
    + rewrite GN1. discriminate.
Qed.

(* [comment removed for export] *)
Lemma rta_phase : forall (t0 t1 a0 a2 a3 a4 a5 a6 a7 : word),
  a0 = Z_to_bv 64 sc ->
  rmrep st m -> mem_inv psegs m -> stk psegs m lo spv ->
  (forall st1 m' (t0' t1' a0' a1' a2' a3' a4' a5' a6' a7' : word) (junk : list byte),
     ta_fail sc st st1 -> ta_rel sc st st1 -> active st1 sc = None ->
     rmrep st1 m' -> mem_inv psegs m' -> rw_cells psegs m' (spv + -144) (FRM junk) -> stk psegs m' lo (spv + -144) ->
     rpres_except (rta_fp st lo spv) m m' ->
     rimplT o (K st1 0) s Q (MS (RR t0' t1' a0' a1' a2' a3' a4' a5' a6' a7') F (Z_to_bv 64 0x1a328) fc None m' (seg_rom psegs))) ->
  rimplT o (try_avail sc st K bail) s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 ralloc_slot_entry) fc None m (seg_rom psegs)).
Proof.
  intros until a7. intros A0 MR MI ST HK0.
  assert (AMS : forall g, active st sc = Some g -> meta_slot st g) by (intros g Hg; exact (gmf_slot _ _ _ (proj1 (taf_head _ _ TAF g Hg)))).
  riprefixT. eapply evt_mono.
  { eapply (ras_entry_walk st m sc lo MR SC CLO AMS); [exact A0| exact ST| exact LO| exact MI]. }
  cbv beta. intros ms' (a1x & m1 & junk & -> & FR1 & ST1 & MU1 & WM1 & MI1 & MR1).
  assert (PE1 : rpres_except (rta_fp st lo spv) m m1).
  { eapply rpres_except_of_munch_cov; [exact MU1| exact WM1|]. cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply rta_fp_stack. unfold spv; lia. }
  clear MU1 WM1.
  rewrite (try_avail_eq sc K bail st).
  destruct (active st sc) as [g|] eqn:HA.
  2:{ (* [comment removed for export] *)
      eapply (HK0 st m1); [| apply ta_rel_refl| exact HA| exact MR1| exact MI1| exact FR1| exact ST1| exact PE1].
      unfold ta_fail, try_avail. rewrite HA. reflexivity. }
  destruct (taf_head _ _ TAF g HA) as [GM GSC].
  pose proof (gmf_slot _ _ _ GM) as MSg. pose proof (gmf_avail _ _ _ GM) as RAg. pose proof (gmf_freed _ _ _ GM) as RFg.
  pose proof (rmeta_slot_bounds st m1 g MR1 MSg) as (Gpos & GC & GI & _ & _).
  unfold pw. cbn [oconc]. unfold wz.
  destruct (m_avail (get_meta_rec st g) =? 0) eqn:AV; cbn [negb].
  2:{ (* [comment removed for export] *)
      apply Z.eqb_neq in AV.
      riprefixT. eapply evt_mono.
      { eapply (rt1_fin_walk st m1 g sc MR1 MSg RAg); [exact AV| exact MI1]. }
      cbv beta. intros ms' ->.
      eapply (rfin_block st g (m_avail (get_meta_rec st g)) m1); [apply ta_rel_refl| exact HA| exact GM| reflexivity| lia| exact MR1| exact MI1| exact FR1| exact ST1| exact PE1]. }
  apply Z.eqb_eq in AV.
  destruct (gmf_links _ _ _ GM) as (nx & pv & GN & GP).
  destruct (taf_next _ _ TAF g nx GM GN) as (GMn & SCn & PRn).
  destruct (taf_prev _ _ TAF g pv GM GP) as (GMp & NXp).
  destruct (m_freed (get_meta_rec st g) =? 0) eqn:FZ.
  - (* [comment removed for export] *)
    apply Z.eqb_eq in FZ.
    riprefixT. eapply evt_mono.
    { eapply (rt1_deq_walk st m1 g sc MR1 MSg); [exact AV| exact FZ| exact MI1]. }
    cbv beta. intros ms' ->.
    destruct (decide (nx = g)) as [->|NEn].
    + (* [comment removed for export] *)
      rewrite (dequeue_self_eq sc g st GN).
      replace (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (@None aptr)
        by (change (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (active (set_active sc None st) sc); rewrite active_set_active, Z.eqb_refl; reflexivity).
      cbn [Z.eqb].
      riprefixT. eapply evt_mono.
      { eapply (rdeq_self_walk st m1 g sc MR1 MSg SC); [exact GN| exact MI1]. }
      cbv beta. intros ms' (m2 & -> & MU & WM & MI2 & MR2).
      eapply (HK0 _ m2).
      * unfold ta_fail. rewrite (try_avail_eq sc kS bS st), HA, AV, FZ. cbn [Z.eqb negb].
        rewrite (dequeue_self_eq sc g st GN).
        change (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (active (set_active sc None st) sc).
        rewrite active_set_active, Z.eqb_refl. reflexivity.
      * eapply ta_rel_trans; [apply ta_rel_set_active|]. unfold clr.
        replace (get_meta_rec st g) with (get_meta_rec (set_active sc None st) g) by reflexivity. apply ta_rel_put_links.
      * change (active (put_meta g (clr (get_meta_rec st g)) (set_active sc None st)) sc) with (active (set_active sc None st) sc).
        rewrite active_set_active, Z.eqb_refl. reflexivity.
      * exact MR2.
      * exact MI2.
      * eapply rw_cells_transport; [exact FR1| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
        intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. apply disjoint_high; [|lia].
        intros lo' hi' [E|[E|[]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
        cbn [ivs_covered]. split; [|split; [|exact I]]; intros x Hx; [apply rta_fp_ctx; unfold RCTX in *; lia| eapply rta_fp_meta; [exact MSg| lia]].
    + (* [comment removed for export] *)
      assert (NEp : pv <> g).
      { intros ->. rewrite NXp in GN. inversion GN. subst nx. apply NEn. reflexivity. }
      rewrite (dequeue_other_eq sc g nx pv st GN GP NEn NEp HA). cbv zeta.
      match goal with |- context [active ?stq sc] => set (st1 := stq) in * end.
      assert (HA1 : active st1 sc = Some nx).
      { unfold st1. unfold active, put_meta, set_metas, set_active, upd_ctx. cbn [s_ctx ctx c_active set_active_map]. apply lookup_insert_eq. }
      rewrite HA1.
      pose proof (gmf_slot _ _ _ GMn) as MSn. pose proof (gmf_slot _ _ _ GMp) as MSp.
      riprefixT. eapply evt_mono.
      { eapply (rdeq_other_walk st m1 g sc MR1 MSg SC HA); [exact GN| exact GP| exact NEn| exact NEp| exact MSn| exact MSp| exact MI1]. }
      cbv beta. intros ms' (a1'' & m2 & -> & MU & WM & MI2 & MR2). fold st1 in MR2.
      assert (TR1 : ta_rel sc st st1).
      { unfold st1.
        lazymatch goal with |- ta_rel _ _ (put_meta _ _ ?sC) =>
          lazymatch sC with set_active _ _ ?sB =>
            lazymatch sB with put_meta _ _ ?sA =>
              apply (ta_rel_trans sc st sC); [apply (ta_rel_trans sc st sB); [apply (ta_rel_trans sc st sA); [apply ta_rel_put_next| apply ta_rel_put_prev] | apply ta_rel_set_active] |];
              unfold clr; replace (get_meta_rec st g) with (get_meta_rec sC g); [apply ta_rel_put_links|]
            end end end.
        rewrite rec_set_active. rewrite (get_meta_rec_put_other _ nx) by (intros E; apply NEn; symmetry; exact E).
        rewrite (get_meta_rec_put_other _ pv) by (intros E; apply NEp; symmetry; exact E). reflexivity. }
      (* [comment removed for export] *)
      assert (REC1 : forall q, q <> g -> get_meta_rec st1 q =
                 if aptr_eqb q nx then m_set_prev (Some pv) (if aptr_eqb nx pv then m_set_next (Some nx) (get_meta_rec st pv) else get_meta_rec st nx)
                 else if aptr_eqb q pv then m_set_next (Some nx) (get_meta_rec st pv) else get_meta_rec st q).
      { intros q Hq. unfold st1. rewrite (get_meta_rec_put_other _ g) by exact Hq. rewrite rec_set_active.
        rewrite get_meta_rec_put. destruct (aptr_eqb q nx) eqn:E1.
        - apply aptr_eqb_eq in E1. subst q. f_equal. rewrite get_meta_rec_put. destruct (aptr_eqb nx pv) eqn:E2; [apply aptr_eqb_eq in E2; subst; reflexivity| reflexivity].
        - rewrite get_meta_rec_put. reflexivity. }
      eapply (rm_block st1 nx m2 (fun q => gmf st sc q /\ q <> g)); [exact TR1| exact HA1| | split; [exact GMn| exact NEn] | exact MR2| exact MI2| | |].
      * intros q [GMq NEq]. split; [exact GMq|]. rewrite (REC1 q NEq).
        destruct (gmf_links _ _ _ GMq) as (qn & qp & QN & QP). destruct (taf_next _ _ TAF q qn GMq QN) as (GMqn & _ & PRqn).
        destruct (aptr_eqb q nx) eqn:E1.
        -- apply aptr_eqb_eq in E1. subst q. cbn [m_next m_set_prev].
           destruct (aptr_eqb nx pv) eqn:E2.
           ++ exists nx. cbn. split; [reflexivity|]. split; [exact GMn| exact NEn].
           ++ exists qn. split; [exact QN|]. split; [exact GMqn|]. intros ->.
              rewrite PRqn in GP. inversion GP. subst pv. rewrite (proj2 (aptr_eqb_eq nx nx) eq_refl) in E2. discriminate.
        -- destruct (aptr_eqb q pv) eqn:E2.
           ++ apply aptr_eqb_eq in E2. subst q. cbn. exists nx. split; [reflexivity|]. split; [exact GMn| exact NEn].
           ++ exists qn. split; [exact QN|]. split; [exact GMqn|]. intros ->. rewrite PRqn in GP. inversion GP. subst pv.
              rewrite (proj2 (aptr_eqb_eq q q) eq_refl) in E2. discriminate.
      * eapply rw_cells_transport; [exact FR1| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
        pose proof (rmeta_slot_bounds st m1 nx MR1 MSn) as (? & ? & _). pose proof (rmeta_slot_bounds st m1 pv MR1 MSp) as (? & ? & _).
        intros lo' hi' [E|[E|[E|[E|[]]]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. apply disjoint_high; [|lia].
        pose proof (rmeta_slot_bounds st m1 nx MR1 MSn) as (? & ? & _). pose proof (rmeta_slot_bounds st m1 pv MR1 MSp) as (? & ? & _).
        intros lo' hi' [E|[E|[E|[E|[]]]]]; inversion E; subst; unfold RCTX in *; lia.
      * eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
        cbn [ivs_covered]. split; [|split; [|split; [|split; [|exact I]]]]; intros x Hx;
          [apply rta_fp_ctx; unfold RCTX in *; lia| eapply rta_fp_meta; [exact MSg| lia]| eapply rta_fp_meta; [exact MSp| lia]| eapply rta_fp_meta; [exact MSn| lia]].
  - (* [comment removed for export] *)
    apply Z.eqb_neq in FZ. rewrite GN.
    riprefixT. eapply evt_mono.
    { eapply (rt1_next_walk st m1 g sc MR1 MSg SC RFg); [exact AV| exact FZ| exact MI1]. }
    cbv beta. intros ms' (m2 & -> & MU & WM & MI2 & MR2). rewrite GN in MR2 |- *. unfold pw. cbn [oconc]. unfold wz.
    eapply (rm_block (set_active sc (Some nx) st) nx m2 (gmf st sc)); [| | | exact GMn| exact MR2| exact MI2| | |].
    + apply ta_rel_set_active.
    + rewrite active_set_active, Z.eqb_refl. reflexivity.
    + intros q GMq. split; [exact GMq|]. rewrite rec_set_active. destruct (gmf_links _ _ _ GMq) as (qn & qp & QN & QP).
      exists qn. split; [exact QN|]. exact (proj1 (taf_next _ _ TAF q qn GMq QN)).
    + eapply rw_cells_transport; [exact FR1| exact MU| exact WM|]. apply disjoint_high; [|unfold spv in *; lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply stk_transport_disjoint; [exact ST1| exact MU| exact WM|]. apply disjoint_high; [|lia].
      intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX in *; lia.
    + eapply rpres_except_trans; [exact PE1|]. eapply rpres_except_of_munch_cov; [exact MU| exact WM|].
      cbn [ivs_covered]. split; [|exact I]. intros x Hx. apply rta_fp_ctx. unfold RCTX in *. atop_facts. lia.
Qed.
End PHASE.

End CANSEC1.
