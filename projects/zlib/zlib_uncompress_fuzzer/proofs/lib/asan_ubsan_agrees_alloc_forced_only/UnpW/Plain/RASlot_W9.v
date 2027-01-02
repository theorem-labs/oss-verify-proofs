(* reloc-zl14c *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A MallocKit_AB MallocKit_A2 MallocKit_A3 MallocKit_B MallocKit_B3 MallocModel_B.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import Malloc_fp MallocNat MallocFacts_AS ASlot_W0 ASlot_W1 ASlot_I ASlot_W2 ASlot_W3 ASlot_W4 ASlot_W5 ASlot_W6 ASlot_W7 ASlot_W8 ASlot_W9 F_ntf_C.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RF_get_meta RMallocKit_B RMallocKit_B2 RMallocKit_B3 RF_mm_syscalls RMallocKit_A RMallocKit_A2 RMalloc_fp RF_enframe RF_malloc_entry RF_malloc_small RF_ntf_A RF_ntf_C RAllocSlot_iface RASlot_I RMallocKit_A3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RASlot_W2 RASlot_W4 RASlot_W3.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RASlot_W9 () := KReplay.lz_vm "#%3wI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4Spec6M!s>$6mstate00C!t:~!t:&4aptrI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!tw,4Init9Datatypes6option00!sH<4list00!x,z!vl&8ASlot_W06ta_rel!t^45Logic2eq!xK~!xK-optr!t6~!t6'6activeK!wdC1!wD~!wD-93gmf!w#~!w#,7m_freed!t9~!t9'<get_me!yn$c!xB~!xB+m_nextC!z~73not!x[D2C:!tsyUnpW5Plain:R!tz%Rep5rmrep!v6z3Lib3Mem7mem_inv!uP~!uP&4PImg5psegs!uJ~4Step8rw_cellsC56Stdlib6ZArith6BinInt1Z3add!#80=Z03!#7cF1!u?~5Frame3stk!wa~!wa&;!z3&Tree<rpres_exceptC;!tI~!tI$9R!#58&7CANSEC16rta_f!{^{!#6V28gmf_geom!#:t73and!#6t{!tY&9!~O+9meta_slot!zv<2le!zu@1!#8p~!#8p+avail!ts>!u7=3pow!u8@2!w4~loc>!s,%Facts_AS5mw_ok!vS~!vS'5m_mem!t7~!t7':m_last_idx!t<~!t<';m_sizeclass!uS~!uS-freeable!#EB~!#EB&conc!#6|~!#6|46rimplT!#5S~!#5S+16ta_act!#:d}6MState2MSC!#N1?7Z_to_bv!#6i~!#6i-2wz!t9~loc=F_m!sB&ree3sx!uQ|Common8PropExec7seg_rom!zv~!zv&<!zv&Kit_BAr!#:['_bound!#Ck~8RunConst4ATOP!#QF8or00!#9|;6modulo!#:`<ge!#?f~!#?f,7gmf_grp!#S[9x!#U5{!#5?/ghdr00C3!}Y%4base6lookupI!s:'gma!s'%!sN,9decidable;prod_eq_dec!#Yp=N00!~e'7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!un%!#9U~!#9U%8s_group!#<#~!#<#&6g_meta!t8~!t8'<g_!#Y1$_idx!zz~!zz'7cellval!#Xk~!#Xk'9cell_rea!#Xm~!#Xm&:get_shadowC!#W@:3fst!sC=sndK!wH~!wH32!#YP75proj2!#6M~!#6M+09tr!|c&K!#6O:1!tY~!tY/8tr_g!}'$!tX76eq_ind!sB87f_equal!sC88!s_%_r!#:?~!#:?,6gmf_mw!#5f~!#5f&m_maplen!#A`~on7RunDraw:atop_range!yB:q01!#F4@;bv_unsigned!#?2;>pow_pos_nonneg!#>#74True!#@>=:pow!sf&!#c';!#l|$2I4!sj&9micromega:ZM!s1';!t#%!vs$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol01!wDB!t876VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!u|C7!sQ'0C!su;5eKind!#t@<uni!t\?4kind!u`8!t|35!sJF3!sJF4K!ulL1!xl>5PExpr!{lF3Op2!tg8!sp2!y`>!vb$1!t8I1!wp<8B!uN&!sH6!|7-CZ!sT$Checker_sou!xM?bool!#{a-!sF81!t@A=!t@0C!{=<4f!#;f:6eq_sym!#W]~!#W]$<!#8'&_lit!xBE3!wzI5!spE7!wI=prod!#Fj~!#Fj'1M!#fC<eqb!sC<4lan!#GE~!#GE&9mask_upto!t;~!t;'@group!#LH,!#PG&!#xi%;from_!s2%!#H^;2idK!xFA1!#j9=N01!t$<4negb!#C%~!#C%&optr_eq!t:~!t:+:set!w7&!t<~!t<'Dset_!xS4!{g<su!{g=3lt!v>~!v>+9span_loo!#WR~!#WR&4UNIT!uh=mul!y$~!y$,ize_!#n&~!#Lk1!#j?$vz!uo<9mod_smal!#uc<4one!$#n<9land_!sI$!#f-~!#|Y048rt1_reg!tf=6eqb_eq!#3Y~!#3Y&a!#3Y~!xA+;!s,%Kit_B;!tA'_eq!ux?!#cT04Init6Specif7sum!#AB$!#@/79False_in!#O|<9bits_inj'!#B+A2!si<7testbit!{r~!{r-07tr_bits!#\]<orb!#CU'4Bool!s'$:orb_true_r!sD68orb_pro!$'v~!$'v-9gmf_a!u>$!t?~!t?3f!vW@4and!#B-=pred!#DaD4!#V;<ones_equiv!{T=ltb_!$'==C!z&&_!sr$!#W0$!#5'Aspec!t>=!{e$!$D985!|L$!#K,3!#Xx-1!#o{~!#o{&meta!#H8~!#H8'5guar!#GY~!#GY&6ta_fin!t8~!t8'=decay_bounce!#oG~!#oG&8upd!#oI~!#oI-;m_set!$4s%!t=~!t=1!$G|$!|_;5ldiff!#l\~5STree5stree02!}7~!}7'2ev00K!t6~!t6-6!t6~!t6'<undef_reason01!$Bu~!$Bu6implT_!tR$!y\<8land_0_l!#?:~!#?:,;rec!{C$gai!#<~~!#<~,8gmf_sc48!#asE7!wj~!wj6?!wj&from_ev!$6V~4Exec8evt_monoI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_!$`&~!$L</mkR!$SI~!$SI3:RSSP_GUARD!tF~!tF54RCTX!t@~!t@56RMLOCK!x1~!x1%5munch!t5~!t5&wmono!#SZ~!#SZ13>ract_span_walk!$j2~!$j2&!$+J$!$Pn~l!#7S-=tr_!$,i,!tC~!tC-<!$g\$_tran!#Nq~!#Nq,0>!tB&!#:7~!#:7'<!s,%Kit_A3<land31!$#|$C<!z|~!z|1!$Y3'5PHASE:ravz_block!$%Q8or0!$1H~!$1H->!#ee%!wS~!#3@/B!$a2&!z1%por!#YW~!#YW,9=disjoint_high!#SA<of_na!#>[~5Cells:!u|%size!$J&~!$J&5=r!#kO$!$I~%!#C-&5Lists4List2In!xw~!xw%Fstk!xr,_!wc'!#DA~!#DA4B!$d|-!#5[%!wS~!wS6I!tP0of_munch_cov!~y83and01!$fv~!$fv::!$fv$_gr!#b&~!#b&,07tr_conc!t=~!#i02ivs_covered!#@k~!#@k8next_walk!v~~!v~/A!#<v,!$|=7!#:++1!#R1<eqb_ref!#R1~!$[a/A!#:O,!u+'!#Px3!$9575!sOK7!#g5D5!}9~!}9Dct!#|%<7eqb_neq!#Hj~!#Hj9kip!z}$".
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
  ltac2:(KReplay.run1z (kr_t_RASlot_W9 ()) [] "#33sp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001\S11g003DS12g003bS13g004ES14g004cS15Q!s%1g005HS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<O1S1=g005mS1>Q13Q14Q18!s\%?O1pB1!tU$@Q1=!s%5g006OS1AQ1?O1g006oS1Bp,2scp,2stf;O3g008_S1Cg0099S1Dg00:aS1Ef<!sN$O2g00<KS1FQ11f;O2S1G!s[$<mS1H!sl$!sN$f<O3Q1CQ12f<g00>ZS1Ig00@ES1Jf>f=O2O1O3Q11!sK$Dg00B5S1KQ1Jf@f?O2O1S1LQ!t4%0O2S1MO3Q!t/01O3S1N!uf%i202mnpB1120g00C_S1O!t#%Q1Lg00D8S1PQ11O1O3!uo$DZS1Qp,2rcfAf>!u7$FMS1Rg00H4S1Sf?O2S1Tg00IaQ1Sf@g00KJS1Up,3spvg00KgS1V!x/2LES1WQ!x'%XO1S1YO1S1Z!wc%[O1S1\O2S1]p,3FRMf8O1O4g00LjQ1SfAp,2loQ1]!s:$NOg00PJS1^!ui'lo!tJ%O3S1_p,1mfB!u-$RES1`!x,%F!v8%Ef:f8O6g00T5S1ag00TPS1bfFfEO2Q1aQ!s:$VBS1cg00V^S1dg00W<S1eQ1J!sM%S1fO1S1g!x^$XgS1hQ1gg00YCS1ig00Y`S1j!uo$!zp&kQ1jQ!zg%lO2S1mO2!t;'Q1cQ1dQ1IQ!s{%nO2Q1hQ1nQ!sL+g00Z>S1o!sH$!sY$!y+&\1S1p!s<&pQ1J!u_%!to$qO1S1rO3!sU'2g00]ZS1s!sU&sQ!sI%t!sI1_HS1u!sI&u!sI&v!sI1a7S1w!sI&w!sI&x!{6'g00beS1y!vm'y!ta-zO3O2!s$1!s~$bfGfF!v,3!w3$!s>$S1{O1S1|!v6&|Q!v\:!sL$}!sL&}!sL/o!sC$!vW+!vJ${!vR1!t6$~!}+%!ua&!vB${!vJ&!sA3u!sA&u!sA5w!sA&w!sA+!s>%y!u]'y!tA+!v/3g00dMS20!}2$p,1Rp,1og00fBS21!s6%2scp,1Kp,4bailfH!s{$7p,1sp,1Qg00h0S22p,2RRfDfCg00iUS23Q1<!tG+GO2O2fBfAg00j;S24g00kfS25fFO1O1Q!sT&kO2S26f@f?f>O:p,1F!s@'j!~5'W!s%-5!s;-!s22W!{n'27O1!s/%8!s/%O1S29!s1'!s$+2S2:p,2fcQ1PQ1=O1S2;fEg00mVS2<Q1SO1O7O7f0Q1bfIfH!yR8JfIO2S2!sd$>!y+%2>!yR:!sL%?!sL&?!yR12=!yR2!s7%!yR,!t6$@O1S2A!yU2!sP%sQ!sD%B!yX2!sD%u!sD&C!y[2!sD%w!sD&D!y^/!uQ$!x=+!tM$E!ya3!v06KfJO2S2FO1S2G!ub&G!v0;!sL$H!sL&H!v02F!v03F!v01!t6$I!|\4!sM%sQ!sA4u!sA&u!sA5w!sA&w!sA+!u|'!uE$!u|+J!|\3Q!|U2Q!|P:L!so$!|P+Q!|K'HfGQ!|F1K!|F$FfEQ24Q25fJ!|<%6fDfCfB!|1'!zx&2;fIQ!zk2!wU1MfLO2O1S2J!w+&J!#50:JfNfMO2S2KO1S2L!sU&L!w[2K!w[3K!w[1!sh$M!w[5K!w[&MO1S2N!w^3K!w^&!sD$O!wa3K!wa&!sD$P!wd/!u$$!vY+!tJ$Q!wg2!u]5OfNO2S2RO1S2S!u]&S!u]2R!u]3R!u]1!sh$T!u]5R!u]&T!z:5R!uZ&T!z:5R!uW&T!z:1!tw$!uT+N!z:1!z8KP!sm$!z85LfK!z82O!z8$JfI!z8&N!z8'!#8M$!z84M!z8<!w,$QfP!z8%U!w&&U!#;t1JfRfQO2S2V!w33V!w31!sK$W!w35V!w3&W!w35V!w3&WO1S2X!w63V!w6&!sD$Y!w9/!t`$!v0+!tG$Z!w<0!u2+SfRO2S2[!u23[!u21!sK$\!u25[!u2&\!u25[!u2&\!y?5[!u/&\!y?1!tZ$!u++R!y?/!y=KT!sk$!y=5PfO!y=2S!y=$NfM!y=&R!y='!#5:$!y=4Q!y=3!v]$UfTO2!vZ21JfVfUO2S2]!vc1!s:$^!vc5]!vc&^!vc5]!vc&^!vc5]!vc&^O1S2_!vf/!tL$!u_+!tD$`!vi-!tz2WfVO2S2a!tz1!s:$b!tz5a!tz&b!tz5a!tz&b!tz5a!tz&b!x_1!tI$!tw+V!x_,!x]KX!si$!x]5TfS!x]2W!x]$RfQ!x]&V!x]'!#3_$!x]4U!x]3!vP-YfX!xc%!vM,X!#Q<&!vJ-1JfZfYO2S2c!vS%!sS'!s:$d!v_5c!v_&d!v_5c!v_&d!v_1!t-$!uZ+Y!v_-!tW2[fZO2S2e!tW1!s:$f!tW5e!tW&f!tW5e!tW&f!tW1!t-$!tW+Z!tW'!x6K\!sg$!x65XfW!x62[!x6$VfU!x6&Z!x6'!~X%!x64Y!x66!v3']f\!x6%!v0,\!x64uQ1Jf^f]O2S2g!v6%!sS'!s:$h!vB5g!vB&h!vB1!sk$!u?+]!vB+!t:2_f^O2S2i!t:1!s:$j!t:5i!t:&j!t:1!sk$!t:+^!t:%!wTK`!se$!wT5\f[!wT2_!wT$ZfY!wT&^!wT'!}O%!wT4]!wT9!un$af`!wT%!uk,`!wT4wQ1Jfbfa!sP%w!sP+a!sP'!uw'!sJ$!tv+a!uw&!so2cfb!so3b!so3!sJ$!so+bO2O3!vfKd!sc$!vf5`f_!vf2c!vf$^f]!vf&b!vf'!|#%!vf4a!vf9!uK$efd!uK3d!uK3ffe!uK-eO2O3g00oE!#]^$gfdfffUfMO6!vP$hQ1dQ1yfgffO2S2k!vg&cQ1UQ2k!#RA,!#Q{'!#Qx%lO1S2m!s2%nO1S2oO2S2pg011FS2q!t<$O1!su$g012oS2rQ1cQ2p!sz1!s%8;!#Rd-S2s!s3/tO2!tm$!skD!s%/WQ1YO1!s$AS2uQ2k!}l0g013IS2v!v$'7O1S2wO2Q1dO3g013iS2xQ!sF+2sO1S2yO2!tl,!#U?$S2zO1S2{O!#C'0!wB'hfgO2S2|!wB0|Q!vp%}Q!vk1Q!vf&}Q!v%'2uQ2|!#3t02v!sg$!ty'Q!tt&|Q!tl$!tW,!{TKi!tr$!{T5efd!{T2h!{T$cfb!{T&gO!{T&af`f_!{T5f!{T3!v3'jfi!uJ+!v0$1yfkfjO2S2~!v9%30!v9930!v90~!v95~!v95~!v94!tG/lfkO2S31!tG&2!tG:2!tG/31!tG431!tG431!tG1!wXKm!tb$!wX5ifh!wX2l!wX$gff!wX&k!wX'efdfc!wX5j!wX3!u{'nfmO2!ux$!uu9!sL%ofnO2S33!sO&!v--3!v-53!v-53!v-2!t,2pf!wH$4!t,54!t,54!t,54!t,/!w3Kq!tE$!w35mfl!w32p!w3$kfj!w3&o!w3'!|P%!w34n!w32!ua/rfqO2S35!ua55!ua41yfsfrO2S36!uj56!uj0!s]2tfsO2S37!s]57!s],!vGKu!su$!vG5qfp!vG2t!vG$ofn!vG&s!vG'!{?%!vG4r!#;\7!u9%vfuO2!u641yfwfvO2!u<,g014E!tM$!u/$fwfjO4g0164S38Q11Q11Q38g016NS39Q39!vJ'D!#J,-yO2S3:O1!#s}%1O2S3;!#@W+>Q39O1g0188S3<!sy$9g018LQ1!s<$`g019>S3=g019\S3>!#9^$:5S3?O4S3@g01:NQ3=Q3>g01:oQ12Q3?g01;MO6S3AQ39O4S3Bg01;k!t-$@Q!s<+Cf1g01<DS3D!t|$O1O6Q1FQ39f0O2S3EO3S3F!uN+g01>0S3Gf0!uF+yO2!uC&!#Xz%g01?ZS3Hf0O!ub$IQ1cQ!s5%Q1sQ3:O!#5?11u!s;$!wR%!s9%3Hf1!#H[0zO2S3JO1S3KO3!#wE$!sb$!tC&!t|%LQ1hf0Q1jQ1XO1S3MO2O2S3NQ38!sS$2Q1Cg01AJS3Og01C7S3Pg01DdS3Q!t5$g01FRS3RQ3=Q12f4!#DW$Ug01FoS3S!s=,f2O2!y7$GLS3T!ua$3i211hpB0121O2!#y8&21opB1122S3UO!#=e'i232g!sR%3O2i241b!s3$4O2Q!yq-Q!yl53JO1Q!yV'!w`-Q!w[0!vL$V!w^+!wJ03K!wE5J!wEC{!#Dd$!w?&!uA/!u;'!u6%!~WKzfyfx!~W6vfu!~W2y!~W$tfs!~W&x!~W'rfqfp!~W5w!~W3!vg:!uP'|O2S3W!vsG!sP$X!vs91sQ3W!{?7W!vxC}O2S3YO1S3Z!v~@!x}:Y!tm+!{Q$[!#3_2Q!#3Z&Q3BQ3Cf2Q!~H/3E!sV,!ud2}!~6-!yV1Z!u\5Y!u\C~!yV012Q!}K1Q3OQ3PQ!}<&Q!}7+5!}7&Q!}2+5!}2'Q!},'!}$1!|{%!v]3!zUK~f}f|!zU6zfy!zU2}!zU$xfw!zU&|!zU'vfuft!zU5{!zU2!zL9p+01@O2S3\!wN+4!wN+!xB<4!xBJ!t++]!{'=\!{'7\!xMBp+01AO2S3^O1S3_!xVU7!xV47!xVR!{|1^!v]+5!v]E5Q!#;C41O2S3`!vg21!vg/!uf$aO!#;A/!v8&!#BW$!vD&3_!vn5^!vn42!vn4B!|@Y8!vh48!vhP!|8Jp+01C!tu$!v&%!|A5~f}!|A1!uK'2f|f{!|D%!sb%!|G&!#8a$!|G3!zr$!#eV<!t$+C!#X6$!xb$7O2S3b!xeC8!xe64O2S3c!xe24!xe/D!#@}2Q3Hf4!xb-4!x84DO2S3d!|f7d!xv45!sd4EO2S3eO1S3f!x|U;!x|4;!x|Q!v`@9!v`65O2S3g!v`25!v`/E!v`75!#DZ$h!vc&5O1Q3f!vO5e!vO46!vO4F!|GY<!vI4<!vIN!|ENG!ts$!v$%!|E4!|f,!|K5FO2O2!|A$!{{&!|Q'E!|Q'!#:]$!|Q7D!|Q6!xC9;!xC67!#6C-!x@$8!x@/H!x@78!{z-8!wk4HO2S3i!{z7i!xQ49!sd4IO2S3jO1S3k!xWU?!xW4?!xWO!u|/9!u|/I!u|79!{>%l!v#&!w6$k!uk5j!uk4:!uk4J!{>Y@!ue4@!ueL!{<NK!tq$!u~%!{<8!{]%!{<5J!{<'E!zf&!{<'I!{<&p!#9a1!{E7H!#8p73Gf;!wh/K!wh7<!zf-<!w;4LO2S3m!zf7m!wy4=!sd4MO2S3nO1S3o!x#UC!x#4C!x#M!u[2=!zE%p!u^&=O1Q3o!uJ5n!uJ4>!uJ4N!zEYD!uD4D!uDJ!zCNO!to$!w@%!zC8!zd%!zC5N!zC'I!yd&!zC'M!zC-!#7_-!zC7L!$2[:3Hf?!y|-?!vr4O!vr$!wU3!sG-P!#@l$!wa0A!sm4QO2S3q!wdWG!wd4G!wdK!yW0q!tt4B!tt4R!yWYH!tq4H!tqH!yUNS!tm$!vh%!yU8!yv%!yU5R!yU'M!xv&!yU'Q!yU-!#5x-!yU7P!#{V<!t7+S!xv6D!w$4T!w$YK!w$4K!w$Hg01I9S3r!#WH,!#?D;JQ3Dp+01W!#Qa'i253gh1!t#$5O2S3s!snGK!#RQ3!#Xv&!ul&!tZK!sj6S3t!#Ye/!tSA+01X!sg15S3u!tV'g01IT!z&&!wd&V!xv$fIO5g01KE!su$tfEf=O4O4Q!uu,u!zxNX!vr$!t+$!zx9T!yT$!zx5W!zx'!{]%!zx,V!zx-Pp!{b+!zx8U!#X&5!vS<M!vS&Z!vS+g01K_!vB1[!t@$fNf1f0O7Q!#^92!t$9O!#XU@2O1!#X\%O3Q2r!|O,!s?$!#h}$!#>\32!#7^,!}1$j!$T'0!$$k$3vO1S3wO1S3xO1S3y!#7r$1!tK,1O1Q!$ac$O!~74f1!~4+O1S3z!yP%i261g!|o$6S3!#y\'!{L'!v1JP!v1A3!v1;3!v1>3!v1-!sN$!ud%!tr3!z|N]p+01\!xf$!z|9Yp+01X!z|5\!z|'!{a%!z|,[!z|-Up!{f+!z|8Z!#`$;!vr9R!vrA5!vr;5!vr5!#RN0!vf3!tUAS!tU1!#]B26!tU%1!tU4!s?$!#]=$!xI46!xI-6!ta,!{//2!{/'!zf'!za%O!#JNRap+01`p+01_!xb9!y'%!xb5`!xb'[!x'&!xb'_!xb-!yG%p+01W!xb8^!#RmKU!#Rm53O2S3|!w72!sb$Gf4!w74!s?$!#[j$!xf+!#Ov/!w'55!w'@!tD/:!tD%5!tD4!s?$!#YN$!xU4:!xU-:!tP96!tP=!xSNep+01dp+01c!xS9!xt%!xS5d!xS'_!wt&!xS'c!xS-!#3=-!xS7b!#O{:<!vS%7!vS4=!vS%8!wq/!#MJ/!vG59!vG=g01MOS3}!yq;[!yq1!sK&!zI,f0!z-&:O2S3~!#?D%2f5!s=&WO2S40fOO6!z~/4!s\'9!#RL$!s@,!s=%XO2S4!t50!s@'<O2S4!$?yLp+01!s'$kp+01j!xO9hp+01g!xO5k!xO'fp+01e!xO,j!xO-!yP%!x9$!xO8i!xO/!wD%!~&141Q3~!u{7YO2!s0&;O2S43O3g01MkS44!ws,9!sZ,>!#<Z$f0f0f[n10112200021012600i271e!wc$7!s|&ZO2Q42f0!wa%39fZ!$yp&39f[f=O3!tw%39f\!$x7$1NHS45Q39f?Q39!wINop+01np+01m!wI9!we%!wI5n!wI'ip+01h!wI,m!wI-gp!wj+!wI8l!wI10126Q3}Q39f]!#D51!v7%^O2!#;y%!|O'F!#:G:G!}C%2!#4p6G!#4p,G!}O93!#4pf22p+021p+020!v|9!w@%!v|421!v|'!|1%!v|+20!v|-j!wE,!v|8o!v|/i283AI1!u=$8i293GM!s3%9i2:4Hgh'!s4$:i2;3!s3$012;!wH5]O2S46Q46!wK/E!wK%^!wK4!wd$Hf_!wK7F!wK-F!wK9`!#5t?Nf!vM%!w>$+020p+01cO4!$^N$!vi+0O!$^T&!tK'!#RM/21O2S47O1S48!t^%48!tZ+!s[/wQ!sL%9!sL&9Q1j!#I8$!sQ4u!sQ&:!sQ&:!#Io%3xO1S4;O1S4<!s\+c!$4c$PTS4=!s^&!$uN%4>Q1iQ!%#k$28O!tw$?O!#Ce&!zDM3!zI,!zD9!~c%!zD52!zD'm!}c&!zD'1!zD-k!zI,!zD720!#]n:!wM13O2O1S4@!vQ&@!wJ:!sX-4O2S4AO1S4B!s[&B!wY@!sQ$C!sQ&CQ!wI2Q4=!sI&D!wD&DQ!w4-!tU=5O2S4EO1S4F!t&&F!tU@!sQ$G!sQ&G!tU8!sI$!$wk%4H!tU+!xaN7p+0!we$25!xa8!y&&!xa56!xa&!#4d%!xa,5!xa-!#9'-!xa74!xa<!vX07!xa%I!v&&I!vU?!s]-8O2S4JO1S4K!s`&K!vd8!sI$!$vt%4L!vd,!t$=9O2S4MO1S4N!t$&N!t$8!sI$O!t$&O!t$&!wdN!vC$:!t@%!wd8!x,%!wd5:!wd'5!w,&!wd'9!wd,!~M0!wd78!wd<!v'0;!wd%P!v$&P!v$7!sU-<!sU%Q!v4&Q!v4+!#8],T!#8]$m!#8]6T!#8],T!#8]'S4R!#8`/n!#8`:!sr0U!sr-U!sr-Sf=!t[,!s?$HfnO1O3g01R@S4T!x/$!#8|%!$ZSR!s%>W!s%:!sA>WQ4!$\E/!s$%S4U!s;5!s$SS4V!$Rp-S4WQ1c!s8,!um~!um&WQ!u=iXO2S4YO2S4Zg01T1S4[!$Kd$TKS4\Q1<p,2spO2S4]O2!xg%!%>l$Q4]O3S4^eS4_Q4^g01U5S4`Q1kQ1lO2S4!$^+'kO2S4b!|-'l!{C%1dQ1m!#i;,000S4c!sK'!sY$dg01U]S4eg01V9S4f!t&%f!#iz$000i2<2HapB012<S4gQ4dQ4e!si'!t'/!sF$hp-0!#kG&2g01V]S4ig01W=S4jg01WiS4kg01XUS4l!sI%Y>S4m!s1&gS4nQ!s%'g01ZFS4o!vb%pO1S4qO1S4rO2S4sQ!sf$Q!sa$Q4qO2S4t!s:1nQ!sb$2S4u!s9'oO2S4vO3S4wO!#L{$ZeS4xO2Q4iQ4jQ4kQ!te'[QS4y!s1%\:!uF$V!#8B%S4zQ4tO3!t<1!x,${Q4vO3O3Q4xO!s`$[S4|Q4jO1!s<$1A!s2$g01];S4}!s^$}!t2%]YS4~Q12O1f3!s;+^7S50Q12f2O2S5!s@$!sJ%O4O4f1Q!si-!s+&!sU%3O2S52!sU/S53!s5/!sp1g01^US54!s7$g01_3S55g01_WS56!s;'`BS57g01`aS58Q58g01aAS59g01aaS5:Q!sQ&Q57Q!sG$Q!sB$bES5;!sB7f5O6S5<g01biS5=!se:cMS5!$Tx%d8S5?Q12Q2mO2S5@g01d[S5Ag01eBS5BQ12Q3yO2S5C!uI$eeS5DO7O7Q1PQ58O1Q55!t47Q!tK9Q!tF$Q!tA%16O2S5Eg01fES5F!s<'W!%Nz$2S5GO4Q5D!t:F:!tQV!uQ$1dO2S5HQ5AQ!t<,!s^AG!sS$@!sS&!tk/!tTW!tI%E!st&S5I!sVBE!sV$C!tL+S5JO8O8O8g01fl!s`,9O2S5Kg01gNf0f2Q4[g01h@S5Lg01h`S5MO2S5NQ1CQ!s9$i@f0f2O2Q5MO3dg01i!}=$1df1O3O4S5Oi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#wA$@i2A4__x!#lL$Ai2B4__x!#]%$Bi2C4__p!sP%C!#5A-Q1af3Q1cf!#=Z$S5P!#7o&f1f3!#?'%cQ1df4O2S5QQ1cf4f3!#@6/f3O2Q1cf3!#>E%!#7]-!#6d,@!s+$A!s+$B!s+$Cf0!#77&!#Kp/DO2O1S5RO2Q3HftO1Q5RQ3Hf[O1f@f5fdO7i2D7__arith!v'$Di2E7__sat12!s7$Ei2F!s7&3!s7$Fi2G7heq_spv!s7$Gi2H5ATOPR!s5$Hi2I1H!v@$If0!#@1$4S!#AR/o!#AR?!#AU,V!#AU,V!#T$8p!sr9!sm0W!sm-W!sm+!$-81X!sK-X!t:9s!t::!#Bm+4ZQ4_Q4^Q4aQ4cQ4gQ4hQ12Q!#8S%!#8O&!#7M%1O2S5SQ!#6w%!#39;J!}n,JO8Q5KQ5O!{A%!{5%!{+%!z|%!zI%Q3LQ1cf0!#D~&5T!y{,!tC$UQ5P!#=Q/@f0Q!#XN$f6O!xh%D!xn%!xc%!xX%!xO'J2H0!t>$J!xV&1f0O2n20010!s#$12!s/&!xv,!sD-211000!s'$Q4RQ45Q!$Km22>!#XZ$D!wC%!#gH$11fsO2S5V!#gH'j!s\&+02?!s\+S5Wp+01U!#gU%DQ5W!sd&rO2S5XO3!t@$2!%?R$p+02@!sg$!t@%!v]+hf0!%?[%S5Yi2K3msk!tE$Kp+01^!t=$!#L%$!z',!tR&Q1h!s0$!%@C&!t=&!#M4+@O2S5Z!s;$CQ1!zH$yp+02Bp+02AO2O3i2L1z!t=$Lg01jK!sg&+02A!sg+[Q5Zp+01JO4Q4\Q1<!#NE%5Z!u+%\g01jgQ5Z!z_C!#E#%jQ1;O1S5]O2Q!#Dy'!s4$!#Dy%iQ1k!s7$S5^!#4M0!#DD%!#Dl$5]!#Dl+!#Df$!#Dc/!sb012<!#6E/!#Be0Q4{Q4w!#B,%S5_!sE4!#D4'!#D%'y!s+$zQ4uO3Q4vO3S5`!#Bp'Q!#Bk5!#Au&!#B[%!s632!s623Q52O4O4O4!}nD!#<S9<!#?WG!$&R%2S5aQ5A!#>B%4XO2!#=d5!#@eTg01lVS5b!t?,3wO2S5c!t7&2oO2O3!tG$a!#@hJ!#>{@g01m9S5dQ5c!swhcQ5F!#?t+!#@hC!#@;Edg01m`S5eQ!#BR+kO2S5fQ1<O3!w>+!#@S$!#7/B!#>}$!#>u$!#>m?!xB$2!|&$Uf!$}t$f2!}&'f4!#?,'5!#?,&5QQ1hf4!|V$!#>c9!#>i@4W!#3Q%Hp+02GO2S5g!#S\-!#4V+!sB$hf6p!$Cx&Mp+01QO8!#8o4i2M!#>e%4!s7$Mi2N!s7&5!s7$N!#99-O2!#7D%2Q5\Q5[!#7:%D!#7O%uO2S5iQ1D!#]A2g01nCS5jQ10!$xE$ncS5kp,1RO1Q5LQ!s@'O2S5lg020HS5mg020eS5np+02Ag021CS5oQ1>Q11Q12f0g0230S5pp+02Dg024dS5qQ5j!$=s$O2S5rQ5rg025?Q5rO1S5sg025[S5t!sI%g026;!#P-'4S5uf1O5O2Q1di2O1xi2P1a!#vM$O!#vM&P00!#?W$dO2!u0$lg026YS5vg0277S5wQ1K!#:>%Cp+02BO2S5xO1S5y!$Nh'2BO2!#;9$z!uF&5lQ5yQ5t!v?'28cS5{p,2scQ!x+$2DO3f0O4!sJ+!t/-4S5|!tu2000S5}!t'+f0!t&/:QS5~!v^$<IS60Q5L!v'%<fS61Q1U!#Ee%+02D!t4$O2S62!#ZV%!#53$63g02=CS64Q!#UO,!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%^rO1!s$~!s$~!s$~!s$~!s$~!s$~!s$OS65Q1U!#<O+1Q!#<J$EQ5qQ5r!s%$sQ5uf2!#;k%!#;a4!#BX$66Q1Ug02?0S67g02@XS68Q68g02A5S69Q1uQ62O1O1Q67O2S6:Q6!$-w$6:O4S6;O2Q63Q6;n!#Q0'000!#9v,!#;V%!#:;$4Q!#;D0112600!sa25|!s7-100g02BcS6<!#@/%!%%W'1f0O5S6=i2Q3st3i2R2m3n20!t,'12012Q12R!#vS6!#R&$!#vS4BO!#vS%=p+02<!#vS+!$xj&p!#wY1!#vS6!$xs,S6>!$4;%!#QZ$!$8\+!$<S-2Q3HfYO!$8,&12f0Q5nQ!%-d&y!x17100!#TS&!#R\%2v!#YO&!$+X+lO1S6?O2S6@O2S6AQ!#Ro&!t@&f!sk'LS6B!sn&!sk&6BQ4[!s6,O2Q6Ag02DQ!sG+@!#RTH6?!#RL-!t\%C!#RO%6@!#RD=6?!#RD?!sb012<Q!#[L6!#[BO!#LH]Q!#LC%fQ14!w=$!#L=/!#\@D!#\-$5UQ1hf1!uQ$!#\'::!#\';M!#I|53O6!ya&XO1g02E4S6DQ6?O1O2g02ER!x<+?!x<D!vz2!#T^%!w#,!#iREBQ12!xq$!#j}'!v79Q6Cf0!u]:!uQ/!$FF1u!$Zp$2BO1O6fW!#Lp'!uZ&!#5{$BfuO2O3S6EeQ6EQ3}!}7/!$'A4!#L_&Q!#Lt/lQ5mQ!#L_$BQ5of!#K12Q5vQ!#K#$62O1S6F!#Jp+C!#Jp$!#Jm+6F!#Ii'Q!#Jh0E!#Jh5!#I_%4S6G!#Jh4!so-~fwQ!#JP&Q61Q63Q64Q65Q1Uf!#8L&HQ1UQ67Q68Q6:Q6H!#8$,I!#8$%I!#8$H!sL26G!#7k0Q6=!#7AJ!#aa$!#7A4C!#7A&>p+02=!#7A+B!#7A,<p!#7F'!#7A7A!$DS3L!x7,AQ5o!xw&!x<+S6JQ5LQ4[Q5Lf0O2S6K!#p5$!xn1Q3H!%kz$!s]&f0O3!wA$!sQ1D!sQ&\!sQ3!z3Jf1!yt3!#Oc$Gp+02FO2S6LO1S6M!z',F!z'4M!z';H!z'6!t#&4S6N!z'Bz!z'0!#QP$6L!#QA0O!z@+Q3Hf]O1!zE&P!zE-8Q!#?\%L!#?\,QQ6P!zZ%QO4S6RO2Q6OQ6R!zZ?G!zZ%F!zZ5N!zZSg02F5S6S!$6~%2ra!z]']O2S6Tp,2gpp,2tpp!#UA'p,2t2p,2s1!{15!%/e&!#h8%!{1,E!{1-!#@1$p+02=p,2a1p,2s3p,2s8p,2s9p,3s10!s+$1p,2t3p,2t4p,2t5p,2t6OK!{e6!%0J/i2S2ZRpB112Sf1!zi3C!zi&[!{s0UQ5MO3Q!#_H&!s[+!#n]$S6V!sF&CQ12f2f1O3S6W!#:f$S6X!s>&1f0O3S6Y!sd,!#q_$6Z!sd$S6[!#>K%6[!sX&3f2O3S6\!s>%g02Gj!t@%f!#o[-!zS$0000i2T1m!~<$Ti2U1n!s1$US6]!u/&6X!ul$T!s+$US6^f0!ul&E!ul&]!ul%S6_!#{<%S6`!#9B%!s9$O3S6a!}6,!#`u&!#p_$4[Q1Df0!#b6%D!sM,I!sR$O2!#BV$!#I5&!sJ1Kp+02J!sJ,!sG&f2!$k{%N!#>T,0!$l2&!sE$!&N>+!#:bLvQ5wf3!#35+M!#351f3!#34:O!#345N!si%4!#31@p+01B!#345!uv%!sj&2S6b!#3C0c!#3C/d!#3C'd!#3C6b!#3C,eQ6d!#3C$eO4S6fO2Q6cQ6f!#3C>N!#3C$M!#3C4!#32BQ!#3,/!~z3!xu&!~z>M!~z'!yj%!~z,L!~z-Fp+02Ep+02D!~zlK!~z1V2NN!y{$Vi2W2G!s2%Wi2X3GNY!s3$Xf1!z~6L!sr$!y[%M!{#-Q3[!{$7S6g!{'+!sI$!{+,S6hg02HJS6if!wT$N!#B;$!#<p'6if4p!zI$!#<^16if!vE$Q!#<LPQ5vf1O1!{X53bp+02SO3f7!{X-!{1&G!{1<Sp+02RO2S6j!{11k!{10i!{1+l!{17j!{1-mQ6l!{1%mO4S6nO2Q6kQ6n!{1?S!{1%R!{1sO!wY$!{1?!uq$o!tT%M!y2$!{4,!%,e,!#5I%p!|$&!{4i!%-A/i2Y2EQ!z/$Y!#;0'6if!tX$PO2S6p!#:V%!{8%a!sI,1f0!$4v%!zb$1!#:s$!#:p&q!s;&!#7R%!s['2f1!s[&S6r!#:j&!$L&$1!#:j$!#:g'J6S6s!#:j>pB0124!s+$P!tn&6q!uA$4!s+$Pf0f7!w4$f1!ts+!s7%!#rQ%1!xt$!}a6Up+02T!}a,6gQ6h!|;4!#Yp3!{^&L!{^<Xp+02WO2S6t!{^1u!{^0n!{^+v!{^7t!{^-wQ6v!{^%wO4S6xO2Q6uQ6x!{^?X!{^%WO5!{9LT!vH$!{9?!%,{&2Rp+02!%,{+2!%,{,2Pp!|,/!{6iU!$mw112V!#78$!#71$!y6$0!xO3!uF%O2O1S6!#u%,S!$qE$!x~+!s>'UO2S6z!#?N?Q6z!#7I-g02Kl!$UB1V!t>%{Q1dO2g02LLS6|Q!#Ar%{!#Ar%}Q1OQ6}O1O2Q!sD+!sn1W!zW%!sU$~!sU$~!#@h5!z\;M!z\<Yp!y3$2S70!z\071!z\0o!z\'72!z\670!z\,73Q7!$[T$73O4S74O2Q71Q74!z\?Y!z\%X!z\N!}e%!z\?X!z\'!#9p$!z\,W!z\-Qp!za,!z\kV!$z~5!x>3X!x>,75!$Zi/pO1Q3H!$5~$!$Zl5pO!$>5+p!$>57p+01KO!$@@;!t6'qO!%?E12ZO2O1O3fY!sK1!t[%K!t[$!#dB&p+01LO!$9u$!$8`&!sr0\!{^$76!#e#&fw!%75&rO1f0O6i2Z1E!sB$Z!$BT&!u]/q!u]-q!u]<LO!$BwIr!su-r!su<M!su9!v,,sO1Q76!$xs$!t+-t!t+-t!t+<P!t+9g02LlS77!t4,v!w`4_!vl%8O3f0!s6$p+01Df6O3O2i2[1P!vg$[i2\2_!$FI$\!$@qS!sJ$1000!zI1!tW1Y!y9%g02MK!s6$Q1d!sS$LQ45Q5Lg02MnS79!#ET'g02NNS7:!y&$f2!#EY$S7;!#=_$Q!s?%[!#>`$LQ6KQ7;!#F8+!sD%^f4!#F8%!s<$f1Q79O3i2]2Ti!va$]!#@T'!sW%]f3O2S7<!#@7$!vx%5LQ5M!s_$S7=g02No!#3b&!uO%`p!#8p&_f4f3O7!u5+P^S7>Q7:!&bC$!sR+_O2S7?O1f4O2!sD$IQ!s5'!#AY,5LQ!sc/!t<+O2S7@O1f5!sc,!s5&!sc&!#lo&!$D#0a!sc+A!}3+!t12+02b!sQ$O2S7B!$GE$S7CQ7:f0f6!tkGbO2S7DO1f7!tk,!s5&!#CN&7E!{$'!~:$!zR+2R!#h3$!t$/7A!u^+!v}%5O2S7F!tVE!u8$G!u8%!tV'!s5&!vC13}!xj,`!sT$!yX,!v81c!uV+H!uG%S7I!#FQ/!tY:cO2S7JO1f8!tY,!s5&!v1+K!v1-4f0Q5Mf2!v+0CQ5M!t9'!v_'!u2'>Q7I!sE&!u1&!sh$O3S7L!tf>dO2S7MO1f9O2S7N!ti'!s8+O!vG0!ti-g02Q;Q7I!%4P$!|,'!ti%!u?&f0Q5NO1Q7Kg02QYQ7NQ7O!#PO$r!ta'N!vW0O!s4$!$nX'!wZ$!u#2eO2S7P!#qn$!sb0!u/%!s@1cf;!#4,1fO2S7QO1!$Rk$!t1-7QO1f;!s`&g02R5!sZ%!%$P&gp+02Zf<f;f0O7i2^2T!$@t$^!#9s$!tS/!sq2Sf!sq?!sk,!#6K4!#6k$212^!s+AQ1cf4Q78!$N8$5Lg02UWS7RQ7FQ7:!#_j%wO1O1S7S!|M%T!y@%7L!xB%S7U!sa%!x4$!yH+Rf0!sg,x!sg%V!|N00124!#3k$g02V5!#{r&U!t@&!#D?-WO2S7X!#>2060!sX0x!sX1YO2!s5/Z!#>J&!$OEI!sy${!sy/!#|$-!sE%|!sE2!$O_-!sH%}!sH1!#|O=!sV%~!u:1[!#|c?!t7%7[O2S7\!#|nP!$L[?2VSS7]Q!#|=%!$IQ$!tb,^O3S7_Q5FQ7_!#y0A!u&$@!wy+Q60f0!sq/`Q7`!~}$!#|C$7\O1!#y^9!#|=5Q6DQ7WO1S7ag02W6!s3$!#y\'7aQ60Q7X!wD-3!#yU%6DQ7YO1S7b!#:b,RQ5M!#:D$7O2S7c!zb/!#?D%Q61f6Q7YO2S7d!{N/Q5M!#7m'!{;&!#k[161!#Wc/h!#k'%7e!xw&1h!sF&!sU+!#W]+!sI%S7fQ7e!sF,3f!#9}0g02WZ!#Wb%0!#Wb;T!s+$U!tm&7f!wA$!#kA%f0f7!zD&y!zD/!$`>E1!$W395`!$VH3!$VF15!$VA43Q53!$V/G!$jmE!$Us&2l!z/%g!$SSg!s|%5!{,+h!{s$!t&5!$-#E!zA$7hQ7^!$,z+!$S3O!wE,1c!$lW$S7i!#5x%2!$Rb$hf2!$S3$!#47,!#45-!}6%!s+$!$RZ%!#Mf3gO!#MU%~O1f<f7f=O5!}`:!$+@'!s-$I!|n1d!zr&eQ7:Q7bf6O2g02X:Q7Yf!$g?B!$Ug%!$2tU!$2i<!$vi83O6S7jO7S7k!x;J!$/w$!$[f$E!x;1!x9F!$X:'aQ3Lf!#O3%1dQ1Uf1!w{8!wu'!$o0%!#9^%3y!$nx$}O1fX!wF&!wf<!$kLV!w0EI!vN,I!$6$F3LQ5U!uM/f0f;!$5l=!ys'4O6Q7Zf0O6!s7$!y|2T!y|,Ff1O6Q7:!#yI%_Q7SO2!#@S$lg02Xg!s<'f5O3!#GV+l!#7O$!#8~$!sa%`Q7VO!|w%!sJ%c!#8o,f0Q1dfJ!sg,:Q1d!#J&$!sn&!s;+7O2Q7Uf0Q79g02YJS7mf7!#G/,79!sZ09Q5LQ5Lp-0f0g02YjS7nQ4en01124!#]e%!#8&$7g02ZGS7o!#:,$6Q7nQ77Q7nf0O2S7!$ws$Ii2_3TB!v~%_!s+/i2`2IL!s2$`O!$wu$]!ta'<Q79O3!$0G$Q79!sE'!tS-100f0!#=T%]i2a2b!#ER$a!ul&1O2Q7mf1O1O6i2b2Hi!si$bi2c1!s1%c!#jO%!#_x$!%t;$45g02ZcS7q!#MX%\p+02[O2S7rQ7q!$^,42\MS7sp,1R!|F$!%jh'7tQ5mQ1e!#H=$dO2S7uQ!sO&2oQ5v!$&J$Q1!$w&%!$HZ%Q1p!s6$5oQ5p!#cS%R!#cS;^p+02]O2S7v!#CL0w!#cS/tO!#cS&x!#cS6v!#cS,yQ7xO2O2Q7yO4S7zO2Q7wQ7z!#cS>^O3S7{!$JZ1Q1p!wB$5S7|!#a1%!$I21P0!y<$}!v<$O1g02^6S7~p,1Rg02_`S80!#az$g02aQS81!wU$Q7qg02c=S82!v]&1!v]21!v]2S!v]<_!u4%2S83!v]084!v]0u!v]'85!v]683O1S86!v`'87Q8!#W|$87O4S88O2Q84Q88!v`?_O3S89!v`62!v`$8:!v`<S8;O2g02dlS8<g02f[S8=!v4'8;O2f0O2O2i2d1r!{[$d!v4&Q!v4<]!w-$O2S8>!v41?!v40s!v4+@!v47>!yk,8AQ8@!v1%AO4S8BO2Q8?Q8B!v1;S8C!{?%3S8DO3S8E!ta&O1Q8E!vQ%\Q7}p,1KO5!#lh%!s/0!#jrI!#l{$!#jr>\O2O2S8Fp+02Wp!#ib$!#ju&!%qR,!#kd&!#sG%!#juh!%r-,S8G!#T%%T!#3]$Q7r!#3^&8H!#7W$!#p'3!#3t%7tf0!#4$8!~Y$S8I!|M/!s:&J!|Q&!zT7!{Y&KO5!zU>LO2S8M!~:&Q!~5%Q!~0'Q!~'%]Q7qQ!}~'!s|&N!t[,8K!}~0T!zp67?!za1!$>a0v!za+!$>a67?!za-QQ8!$>a$8QO4S8RO2Q8OQ8!$>a?`O3S8S!v>6!t$$!v;?TO2Q8<Q8=Q8NQ8T!}\'!}W&7{O3S8!yh$]!{Z%U!t?%]Q8M!{ZdZ!{_%!{Z>]!{Z%Vp!#}c'!{Z,\!{Z-V!{_-!{Zk[!{Z/WO7S8Xf0!#AL$!sE%!$My6L!$1@,!{D&f0Q!zA%Y!zAKf1Q!w^,!s3&!w]6Z!w]-Z!w]+Y!w]%g02g:g02hdQ12!#:g%jLg02l4S8[Q2oO1S8\O1!sD$!%T2$B0000O5S8]i2e1cn0112e!#@o&S8^!xF+8W!$K9'!#jC%d!v'7!sX-!xxT!xa5f0!x^~!x^2!uU&K!uU@!xZ4f0!xOHf1!}#&1d!xH;_!xH-_!xH&f0!xG%Q8]!w`1!w'oQ1dO1O1S8`!w/~!w/5Lg02mfS8a!yW2\!z\3!#<=\!#;~/!uU+!#;r~1O7S8bO8!#3'E1d!yPA\!~y&1d!yQ-L!yQ2!#@-$cp!#@-+c!#@-&1d!yRC8bO7eQ5n!tY$!#<q,8>!#FA'!#G~48J!#9Q?!$0D$oaQ8dO1O!w6$[f1O6Q1I!s~$S8ep+02NO6!#6FGQ8eQ8dO2S8f!vL&S8g!vOB8M!#:{&I!vO;h!vO-h!vO'8f!vO%S8i!vR>GO7e!#@y<Q5M!#@z,8gQ8i!#;i'S8j!#;u4!sv%!{k4[Q7t!#7N4!s\/8!tS>79Q!t:<S8k!#Q|%1!uQ$!#Qx$aQ1J!#@v%P!#@v6r!#@v0l!#@v/r!#@v'm!#@v6r!#@v,nQ8!%@A$8nO4S8oO2Q8lQ8o!#HY<!~8$\O3S8q!yc$O2g030CS8r!t{%!sG&!sB%4!ym6!$6b4!sp'!#@CL!#6,$p!#@C=[O!$4k%!#6;$!#@@+Z!#:`,!#3{%+02R!#4$k!'Lz/S8seQ8sei2f2MZ!xH$fi2g3AI!#\B$gi2h3SCZ!{s$h!#UP$OQ75O1!#IM%!#NA$!#9'$!~D&O!$K}0!sN/[p!$44&Q!$am71e!#3R$!#JF$t!$L<7!we57{p+02]!zw/WO7i2i3AV!#^s$i!$,W'8H!#\&$6]Q6^f0Q1e!#J_%u!$XH%!#YX$Q!s6$!%Hg+!$8%/^!#3]$v!s@$!%ie'6O!$[[$8w!'-J+5Q2z!#;q$xO2S8y!#3\%Lg0326p!#zT/^p+02QO4Q1hQ8vQ8x!#mmC!#fl\!#k<EB!u{$!u+$z!#f#%S8{!#m'Ag033f!tAYFQ5H!#g7&6S8|!#n=B!#hF-!%\&U7^!%\&08}Q8{!%B$&!#h^M8y!#m_%!&U2%7n!#t:%8~!$97'f2O2S90!%YC$!yE0!s8$hf3!w/$O!%YU@!%YI&uQ7MO1S91Q4<O2Q91f5f;fX!#n'B!s+$IQ86p+01m!%P0+!tX%Q86!#}2$86!tZ&!#fW%!%Bu$!$5f'92!#Fb6!$Ek:U!#8g6A!#8g/93!#8g/w!#8g&94!#8g6A!#8g+95Q9!$70$95O4S96O2Q93Q96!#R_>a!$E\$`O5S97!#7rK!#\N$!#7r2!~J$98!#5++!#7h+!&FN,!#E9&!#8\%!#7hh^!#GA634JS99!#:hCS!to%!#:hL!#;o$!#:h39!#:\%!#8H$!ur,^!ur-!um&+02V!url!'\&,S9:g036HS9;Q1Sg0381S9<Q38!+9U%!s/o@!s%$aQ1CQ9<f:Q22g0398S9=!vT5f9f8!vN$!vI%!vz$O2S9>p!#>H0+02kp+02jO2O2f7f6f5f4f3f2f1!vM,!sU%g03:]O2S9!$xw'UQ1Ug03<US9@!#9a&nO1O1S9AO2Q68!s;$8O1S9B!tP+CO2S9DO2S9E!s~+>GS9FO2S9!'}R'UQ9FQ9CO2O2S9H!wvNO!wv%!sl%j!%zo8!&&M$S9IO!%7F-9JO2S9K!xW'f!&4g-3Q1ag03@;S9LQ4iQ5jQ12Q1!tl$!$x'$2!#4X+kp+01_O2S9N!u?$NQ3MO2O4Q4|Q9MO1S9O!~b%h!$EF$ag03AbS9PQ1S!s=/Q1RQ1S!~B%QQ!+=1%!#5,%_!#hX;!x='S9R!#5<0S!#5<-p+01B!#5?'T!#5?59R!#5?,UQ9T!#5?$UO4S9VO2Q9SQ9V!#5?>kO3S9Wf0O!'rN'i2j2m!&?A$jO2i2k3a7!s5%kO2i2l3a6!s5%lO2i2m3a5!s5%mO2i2n3a4!s5%nO2i2o3a3!s5%oO2i2p3a2!s5%pO2i2q3a1!s5%qO2i2r3t!s5&rO2i2s3t0!s5%sO2S9Xi2t3ms!s8%tQ9<!#9S3!#7O+!$<|'tQ!~X$CI!sP%!#:?&]p!$MO&Tfvp!#B6/Np+02FfPfufQ!#5=Hp!#XY+!#4xdp,1F!{B$fHf!%'4$f!&lL&45g03EDS9Y!&lE3p+01VO3S9ZO2Q9YQ!&lw3f!z<$!&lb&p+01XO3!%qy%!&le2i2u1s!s3$uf|!$5`%3Qp+02bQ9ZO2g03G0p!$MH/bQ9!ux$VO5O6i2v3Ho!wn%vi2w2!s2&w!%Xu%!$R`,!%jA1p!$L@$!tY&!tu$DQ3GfvO1f`O6f!$w/%^Q9<Q9X!#7e~!#7e&;Q22Q!#7`@!#7S6lp!|h$!#7S>9?Q9EQ9GQ!#66U!#5U8S9!'IO%!#5S$!#5H4lp!&_A$S9\Q1UQ9\!#5H&!#5@&i!#5%&!#5;'!s8,!#512`!#51;!us'S9]!#510^!#512C!#51'_!#516]!#51,`Q9!'AZ$9`O4S9aO2Q9^Q9a!#51>lO3!#5-+S9b!#Mi%j!s-&k!s-&l!s-&m!s-&n!s-&o!s-&p!s-&q!s-&r!s-&s!#F\KW!#F\6H!v;1!$}[0y!v8+!$}[67H!v8-eQ9!$}[$9eO4S9fO2Q9cQ9!$}[?c!x^%b!#Cc+f2!$b}$!|[~f=!|[Ynp+02m!|[~!|[7!|XAnp+01bO2S9g!|X$g!|X3k!|X4k!|X<b!|X<!up'S9h!yC1i!|X3E!yF+j!|X7h!yF-kQ9j!yF%kO4S9lO2Q9iQ9l!yF?n!|X/!|Um!z&~>!z&<:!z&?o!ud%!z&~!z&Top+01cO2S9m!z&$m!z&3l!z&4l!z&<c!z&<!up'S9n!z&1o!z&3F!z&+p!z&7n!z&-qQ9p!z&%qO4S9rO2Q9oQ9r!z&?oO3S9s!z,u!#7TK[!vB<gp!$\f%9!$}U09!$}U0}!v?+!$}U69!$}U,9wQ9!$}U$9wO4S9xO2Q9uQ9!$}U?g!xe%f!#7c,6!#7cm!|V1@!|V<<!|V>31p+030!|V~!|VT!ta$1eO2S9y!|V$y!|V3n!|V4n!|V<e!y:;!up+S9z!y:1{!|V3H!y=+|!y=7z!y=-}Q9!+&k$9}O4S9~O2Q9{Q9~!y=>31!#7Zp!yquA!yq<=f9!yq=!uS&!yq~!yqT2p+01fO2S:0Q1UQ:0!yq3o!yq4o!yq<f!yq<!up'S:1!yq0:2!yq3I!yq':3!yq6:1!yq,:4Q:!#Om$:4O4S:5O2Q:2Q:5!yq?2!yqo!#7>E9Wp+02j!#5G,:!#5Gd!zK1C!zK<?f;!zK=4p+0!+,Z$!zK~!zKQ4p+01hO2S:6!zK$6!zK231!zK3!s8-!zK3h!zK<!up'S:7!zK18!zK3K!zK+9!zK77!zK-:Q:9!zK%:O4S:;O2Q:8Q:!%oj>34!zKi!y`lD!y`<@f<!y`=5!uB%2S:<O2S:=f8!yf~!yfO5p+01iO2S:>!yf$>!yf32!yf42!yf<i!yf<!uv,!$F60:@!yf3L!yf+A!yf7!$F9,:BQ:A!yf%BO4S:CO2Q:@Q:C!yf?5!yfg!#5'Fs!#H@$!#5'+>!#5'[!z@1F!z@<Bf>!z@=7p+036O2O2f:!z:~!z:O7p!'2e$S:D!z:$D!z:34!z:44!z:<k!z:<!up'S:E!z:1F!z:3N!z:+G!z:7E!z:-HQ:G!z:%HO4S:IO2Q:FQ:!%ld>37O3S:J!z=_!yRcG!yR<Cf?!yR=8!u4%2O2f;f7!yR~!yRM8p+01lO2S:K!yR$K!yR35!yR45!yR<l!yR<!up'S:!%kY0:M!yR3O!yR+N!yR7!%k\,:OQ:N!yR%OO4S:PO2Q:MQ:P!yR?8!#4f^!#R{Kg!v#<!#8Z$O2S:Q!v#1R!v#3J!v#+S!v#7Q!v#-TQ:S!v#%TO4S:UO2Q:RQ:U!v#?3!#:5%!#6X,B!#6XR!{{1I!{{<EfA!{{=:p+039!{{$=f9!{{~!{{M:p!'=k$S:V!{{$V!{{37!{{47!{{<n!xz<!up'S:W!xz1X!xz3Q!xz+Y!xz7W!xz-ZQ:Y!xz%ZO4S:[O2Q:XQ:[!xz?:!{{Y!y>ZJ!y><FfB!y>=;!tx%2O2f>f:f6!y>~!y>K;p+01oO2S:\!y>$!#s1238!y>4!s8$S:]!yA8o!yA<!us'S:^!yA1_!yA3R!yA+`!yA7^!yA-aQ:`!yA%aO4S:bO2Q:_Q:b!yA?;O3S:c!yDU!#69E:!u`$6!#4?,F!#4?I!yv1L!yv<HfD!yv==p+03<!yv$@f<f8!yv~!yvK=p!'Br%:d!yv$d!yv3:!yv4:!#46:21!ys<!up'S:e!ys1f!ys3T!ys+g!ys7e!ys-hQ:g!ys%hO4S:iO2Q:fQ:i!ys?=!#46P!y,QM!y,<IfE!y,=>!tg%2O2fA!#:?%!y,~!y,H>p!'Ef$S:j!y,$j!y,3;!y,4!s8$S:k!y082!y0<!us'S:l!y01m!y03U!y0+n!y07l!y0-oQ:n!y0%oO4S:pO2Q:mQ:p!y0?>!y0O!#3rFc!|;$!#3r,J!#3r@!yb1O!yb<KfG!yb=@p+03?!yb$Cf?f;f7!yb~!ybI@p!'J\%:q!yb$q!yb3=!yb4=!#3i;4!y_<!up'S:!$\v0:s!y_3W!y_+t!y_7!$\y,:uQ:t!y_%uO4S:vO2Q:sQ:v!y_?@!y_I!xtHP!xt<LfH!xt=A!tV%2O2fD!#9a'!xt~!xtFAp!'N{%:w!xt$w!xt3>!xt4!s8$S:x!xw85!xw<!us'S:!%H?/S:z!xw3X!xw+{!xw7y!xw-|Q:!+j?$:|O4S:}O2Q:zQ:}!xw?A!xwG!#OWJ23!ug<?!vK$O2S:!%RF0;0!ug3V!ug';1!ug7~!ug,;2Q;!%T+$;2O4S;3O2Q;0Q;3!ug??!x8&!#5J,N!#5J7!{K1R!{K<NfJ!{K=Cp+03!+Pr$FfB!#I$%!{K~!{KFCp!'Sn$S;4Q1UQ;4!{K3@!{K4@!#5A;7!x_<!up'S;5!x_16!x_3Z!x_+7!x_6;5!x_-8Q;!%g3$;8O4S;9O2Q;6Q;9!x_?CO3S;:!{K?!xf?S!xf<OfK!xf=D!tH%2O2fG!#;',!xf~!xfDDp!'Xw%;;!xf$;!xf3A!xf4!s8$S;<!xi88!xi<!us'S;=!xi1>!xi3[!xi+?!xi7=!xi-@Q;!'V<$;@O4S;AO2Q;>Q;A!xi?D!#53>!#5'E;:!{'%!#31+R!#31-!y@1U!y@<QfM!y@=Fp+03E!y@$IfE!#H''!y@~!y@DFp!'\F$S;B!y@$B!y@3C!y@4C!#3$;:!y=<!up'S;C!y=1D!y=3!&Pq';E!y=7C!y=-FQ;!vk$Q;FO4S;GO2Q;DQ;G!y=?F!y=9!xR6V!xR<RfN!xR=G!t4%2O2fJ!#8V-!xR~!xRCGp!'`^$S;H!xR$H!xR3D!xR4!s8$S;I!xU8;!xU<!us'S;J!xU1K!xU3^!xU+L!xU7J!xU-MQ;L!xU%MO4S;NO2Q;KQ;N!xU?GO3S;O!xX5!~gGO!u;%!~g,V!~g%!y2-X!y2<TfP!y2=Ip+03H!y2$LfH!#G1+!y2~!y2CIp+02=O2S;P!y2$P!y23F!y24F!~^<=!y/<!up'S;!#lr0;!#lr3`!y/+!#lr6;!#lr,;TQ;!#lr$;TO4S;UO2Q;RQ;!#lr?I!~^1!xA,Y!xA<UfQ!xA=!uT%!xA$M!#7{-!xAu1!xAKJp!'GW$S;V!xA$!#l93G!%#J$!xA-!s8+!$hA$!w`$W!xK2>!xK<!uz'S;X!xK1Y!xK3a!xK+Z!xK7X!xK-[Q;!+~%$;[O4S;\O2Q;YQ;\!xK?JO3f1!xK'!#L7K?!uO<K!s{%2S;!$\_0;!$\_3b!uO+!$\_6;!$\_,;`Q;!$\_$;`O4S;aO2Q;^Q;!$\_>3K!x#%J!#4C,Z!&=L&9<f[!zz<WfS!zz=L!t%%2O2fOfK!#F;+!zzu3!zz045Q9<!u%<XfT!u%=M!u-$!u%$P!#6B-!u%u!'zc,Q9<!|~?Np!'?/%;b!|~$b!|~3Kf5O3S;c!}%0!s;$!}%,5O2S;d!}%2!&_Y;!tB$3MO2S;!#i60;!#i63e!zX+!#i66;!#i6,;hQ;!#i6$;hO4S;iO2Q;fQ;!#i6?NO3!,/N$O2S;j!}+NC!uR<O!s~%2S;k!uR1l!uR3f!uR+!%<r6;k!uR-nQ;!%<r$;nO4S;oO2Q;lQ;o!uR?!x,&NO5S;p!}/+1!+>+&pB012t!y0?Mp!'Vx$S;q!y0$!#bH3Jf4!#701!s8+!y,%4O2S;r!y,2A!vY<!|,'S;s!vY1t!vY3!&ec';u!vY7s!vY-vQ;u!vY%vO4S;wO2Q;tQ;w!vY?MO3!,?f$!#<S&;cQ;!#B\4!vu,!~m<ZfV!~m=!yA'O2fRfN!#H?+!~mu6!#4p,7f0!xa<Pp!'gI$S;x!xa$x!xa3Mf7!xa2Nf8!xa/8O2S;y!xa2E!xa<Q!tD$O2S;!$Um0;!$Um3h!xa+!$Um6;!$Um,;}Q;!$Um$;}O4S;~O2Q;{Q;!$Um?QO3!,1v$!x_%!uU+Of9!uU/9O2S<0!uU2F!uU<R!t%%2S<1!uU0<!$QQ3!&ej'<!$QQ6<!$QQ,<4Q<!tv%<4O4S<5O2Q<2Q<!$QQ?RO3f9O3!#58M!&h4;3!v6$RO2S<6!uK17!uK3j!uK+8!uK76!uK-9Q<!&Cp$<9O4S<:O2Q<7Q<:!uK?!&h7$3R!%6J0!}>8^fZ!}>=!uG'O2fV!}@/!}>u:!}>3!y}'Qf;!y}/<O2S<;!y}2I!wX<Up+03TO2S<<!wX1=!wX3l!wX+>!wX7<!wX-?Q<>!wX%?O4S<@O2Q<=Q<@!wX?UO3!,2'&!uA'=O2S<A!uA2J!uA<V!sm%2S<B!uA1C!uA3m!uA+D!uA7B!uA-EQ<D!uA%EO4S<FO2Q<CQ<F!uA?VO3f=!%LkG!uI%K!uI<W!su%2S<G!uI1H!uI3!&ho'<I!uI7G!uI-JQ<I!uI%JO4S<KO2Q<HQ<K!uI?W!|>%V!|>Fbf^!|>=!uG'O2fZ!|@/!|>u>!|>21T!y_2!&eL;3Yp+03XO2S<!$EW0<!$EW220!w<+!$EW6<!$EW,<OQ<!$EW$<OO4S<PO2Q<MQ<!$EW?YO3f@O3!u#&N!u#<Z!sS%2S<!#Vc0<!#Vc221!u#+!#Vc6<!#Vc,<TQ<!#Vc$<TO4S<UO2Q<RQ<!#Vc?ZO3S<VQ10g03HeS<Wp!%4C-3[f0p+03Og03JY!sA%+03[p+02O!uS<[!t#%2S<!#Sk0<!#Sk222!uS+!#Sk6<!#Sk,<[Q<!#Sk$<[O4S<\O2Q<YQ<!#Sk;S<]g03LOQ<]O!+];$!&at$!+bA7p+02Q!'B|$3]!+m>,!&bL%!&eA$;!&6>%!sh<S!sh&_!+c-<3c!%7?&!+b+&p!+KQ$S<^p+025!+c&0<^Q!+j^$!+WC1p!#v&%<_!t,/!+W`&!su$!u6$!+vB0+03cf6!%[U&3!-[t&f!+aA/<_!ts$!tA88O2Q3gO3Q!+a5Dp+02:!+a84!ur$7!sx,9O2Q<`!+a6+!s:$f!+Yi%!s5%:f7O!+a<'p+02;f8!#TH$39f!+x$$!u]4ff9!u]0!+_U+p+02<!+_X6p!#b;$!+_[1!}4$FQ11f:O2S<a!vs8hf;!t<-i2x3Hg!+\R$xi2y2Hh!s2$y!tU$1!tG8<O2S<bQ<b!tJ-!t_%!tM'9!&OU'!sB'>O!%>;0G!yp+0!sH&WO1!#Gs$6!s{0WO1Q!u@$!st/XO!+&L5!te$!zp,!%?H+3gO2S<dp+02L!t++<d!tS$!s4&!sQ+hO2S<e!t$&!uE'>O2S<f!vl8l!-a6$!za7DQ<eQ<c!t25iO2!t#&=O2S<!za'D!~S$D!%pK&1!zW&3k!zW2P!zW/!sx%jO2Q<f!zW'!s:&f>!tI&!s5$kf?!zW'!s7%lf@!'%K&fA!t@$!uS4ofB!zW3P!wN$!sg$m!&{}43nO!'<J&!ss340!,%G/!z/'z2g!%DZ$z!sq3mO2S<hQ<hO3!&K`~!&K`58}Q7j!&PW,8|!&JeR8wf1O2Q8~!%`88h!v4,4p+043O2O1S<i!%fW$<ip+01E!&J`B!tB$xfAf1f5O7!vP$!&vX${2H!%q=${!sI$J!&DG'!+4m&0!x:&In2002!yp%00010!|c0!zV$!y&5kf>!{W4!}$%Q<cO1f0!'C9$Q<gO2!tF&I!s+$x!s+'0!s+'yf9f1f5f6O8p+02<!&Jn'!u/W!#:^7!u99bf5!u9;3!u9,!#9$&!u>3y!u8/!zy%!s+$1O6O6Q!-n`/0!%m:+!%r:'3[!&L4$!#I3Cf2p+03\!#G8Ehfd!#G8098f`f\fXfT!#fK$!#F|t!'Lk/!uu$Lg03NGS<jQ9Jf!}w$[fCfgfcf_f[fWfS!#j%$p+03Qg03PL!w\&9JQ1!-cG-!s/$!%[H1<k!#4x%!sU$9J!&Lz$!s4$O2O3f!&v$$DQ1E!vQ$p!%]i%<lQ!%P~53\!%P~/3OQ1E!#G$%P!#DS;\!x$&S<mO!#C=/n!#DS23O!#DS&o!#DS6m!#DS,pQ<!,N+$<pO4S<qO2Q<nQ<q!#DS<r!u6%3!uX&g03Pf!u/%!sA&!s?%4!#;+'1Ef1!sS&!uw,[O2O3ep+03Nf2f3g03R\S<sQ1S!#_a8\p!'=q%<tQ1UQ<t!#_a-S<up+03YfCQ!-s2&!xR$O!t9$Hf;f7g03TPS<v!#M4$<uQ1]g03VEg03Ve!sY0!x\%wg03X!#Mb$!wB+Yp!'0x&!#f^$p+022O7Q1!'&g&<t!%pP+!tr$1jQ19O1S<xO2S<y!-338<y!-/8-<!$I9$!z$%2vQ<tQ<xO!-+=$O!#zu+!&[c$!v9$]p!'GA$S<z!tM0z!s_$S<{!tE:{!tE0z!tE2z!tE1!wS%g03ZNS<|!wg/f1f0O4S<}!x#9!'$e$O2S<~!td$~!x#/O!+78%!+bQ-=!%sa%i2|2h!'&=$|i2}2l!-$<$}f0!ut0_p!';H%!uq/~!uq%=1!uq9=1!uq0~!uq2~!uq3!s~'!t@%ap!'<J%=2!t5&3!t5:3!t5/=2!t51!sd&!t5&!vR&!vy%!vj;d!#EN$2S=4Q1UQ=4!vj2=!%w<-|!vM0!u3'c!#FN$2S=5!tM%!-:^:=4!sF&!u8-4!u824!u8Tgp!&Z[%=6!t3$6!u82!&}N$!s^5!&4M&S=7!s^$7!s^'!zD+2f1O4S=8O3!tQ&=8!~z%=9Q1cf!u_0S=:!#|M%!t74ip!&?Z$S=;!t7$;!t743f2O4S=!,0C%!sh5jp!&Wj%==!sh$=!sh&S=>!sW%f1!ss,6f5O4S=?!{o%6!ts/!%}>%=@!ty+=>!s_,4f3O4S=A!tT;kp!%{X%=B!tT$B!u>45f4O4S=C!#Ip$9MQ12!sn$!%n|%Q12f0f0i2~1p!'Pf%~0!'Pf%L12!&~5$7S=D!tH3lp!'2@%=E!tH$E!tH$S=FO4Q=?!#J>'2Q=Ff5!tK@1!tF?G!tF3mp!'1$%=H!tF$H!uh47f6O4S=If!&xq+=H!#qh$C!sn,np!'0p$f8!#Kr'!sA'op!'0X$f9!&g?'!s?$40p!'/1%=J!s;$!sZ%!}&&41p!',N$!t_$f:O3S=K!',2$!zR0L!#D4,L!sj,=J!s^%9!t]$=K!tG'!t+'2p!%P,$!sL$!s@$cf!-J,/!sw%S=M!'721!s`$41O2O1S=NQ12Q5!'An&5nf1!'';$p+02KO1!~}%d!ze$!tI,5p+02iO2S=O!xS&P!{$212Si304MSKRpB113!uT%K!#:a+=NO2Q1hQ=N!-n-'!tP&!tv,3!t{$O2O!tb-J!tb/!wQ/4p+02hO2S=Q!wQ&!|'/=OQ=PO4S=R!y,,0f>O4S=S!uS26p!%v&%=T!uS&U!uS4Zi313l!%n$$31!t;4Q!x-$Q!zG3Q=Qf=O4!u/+=P!tx7TQ=U!s[0Tf0!s[$!ts/7p!%il$!xk%!tm623hi!tm%!t0'=RQ=R!#R-C!tC&!'~b3!&}H,!+oO'=V!&77`!&v2&!&7:$<x!+Rg&7h!&|=P!sn1!w;$3S=W!sq0!&|FH!ut&!w0$f0!ta$!&w:'Uf1!x~&Xf2O!&w74A!}4/!wm&;p+02oO2fG!#SXGZf>f4!%yD'Zf>f5f:!s4&S!x;$0!#3|&3!,E[$p+01[O8f;f0O6i332H2pB213!#K&${f:!#R6<!#R@C~!#R@+9M!#:a%0Q=C!#:R$5!#:R4!sd$~Q=AO1S=Y!#R%$9MQ=C!#3q$Z!#R#&!'MP'!#=G%<Q9OO3Q7n!'9E$!s~-f!+8c+!'Is,S=[n!+ci3!sI,!{\%!s+$!uG%\i342BC!s8$4!'J|'1!sf&!'J|1i352B!s2$35!sR?212IS=\!'/HQ5_!'/5;!|q&2f2!+y3,!|}-!|za!'-6$7O2S=]!|#$]Q!',T$!'7J+[O1S=!-jj$!'/PfEQ5AQ=]!'/@SA!'/@+!tj&\!tb-!'/H]2Q60f1Q!uY$!s7$!&@6%c!'/J'!,`K$!&@58!'/E'!/Dl$4]!zf,p,2LOp,3CLO!&@<BQ!,/|0]O2eS=_O6O:g03ZeS=`Q1SQ!#R5'!/F$&p+03Gf;f7Q!#R$+!sB%60Q1]!s1$O2S=aQ!zPK!#8/2!#7rbE!#6l/S=b!x_+=b!#6zQf0f1O2S=c!wj%2O2S=d!#6m6!ux%!wM-!wH$!#6gAS=e!w5&\]S=fQ!/IY$!w6'+03Fg03^^S=gQ1_!wP,!#VJ%`gS=!va%aQ1cQ<z!'<h$hf0Q!#T%$3M!#T[$S=iQ!/Jq4!#Kr$j!uC-OQ4eQ12Q=ig03aB!sW5p!'hs&!&2I$!#A&-3^!sC$!#D+%aQ7i!'7W'!%aJ$S=!,W{$B!'F:F!y-\!#i?8=b!&KoAhQ5dQ=W!~6'7S=l!yJ,l!yJQaQ=c!+Ah$=!-49'=d!v+%=XO!#=E9f6Q=5f5!'5EC6og03cAS=m!#~10^!wb'3RO5O6O8i362HxpB0136!to$OQ7oO4g03e0S=n!yg%O2eO7O6OG!x3&!#`m&Q!t,3!s?%p+03PO5O6i373TR!tb$37i383st!s3%8!$0[E<V!{-$!#fOEefa!$-a<!$&k&O2f]fYfUfQ!$X/$!#fct!+=7/ei393MR5!vx$9i3:3MI!s3%:!#=911!#=e4;2WM!sR$;!sRE<2MU!sR$<!sRCf\!#B8$!+}&-1!s~<=2m!t~%=!s~7!&g`$!sR%!s+$k!sLHl!sLHm!sLHn!sLHo!sLHp!sLCi3>4a1'!#Ke$>!szHr!sLHs!sLHtQ9<Q!&Mf~!&Mf-9[O3Q!&7st!s-&tf0!'vJMV!#my57!$>N0=!&&^/!'Xe$kO2S=!&&[67!$>K,=qQ=!&&[$=qO4S=rO2Q=oQ=!&&[?bO3p+02a!$]X,!$SO,112teO6O8Q!&h+,!&x^$1iO6i3?3SCYpB213?pB212i!s+$!xS%iQ!&dE'!'?f$5Q7qQ8>!'>95!&mE-!'=pT89Q!';^@=sQ!'0JL!';J=8SQ!'95>=t!'-I'!sm&=t!&|L6=up!&|L'=u!wN%]Q=sp!'-MB!'%,'T!'Wy%!'E6$8!+$B$4Q8kQ8t!#`u$JQ8Dp!#f7$Q!&n\$QQ!'8X%!s=%!&n\I!sk&!tR-GO7S=veQ=v!,oD$i!&qx0!#R2'!xy%ai3@4SCNZpB013@f!'cr&12u01!vY%71112Ui3A3s!,<5$3!#JY$V!s+$W!s+$Xf8f0!%vp$O9!t#$!z4$2I!u:4!+B>>MO!+9H5!$0Y$6!wM%RO3!#c0$w!sO-!}p$!$Ri;!+->%O2S=!'cI0=y!~#0!$U='=z!~#6=x!~#-{Q=!#rr$={O4S=|O2Q=yQ=|!~#?R!~#%QO4S=!%8|2!+9Ua!+D6$p,!&sw<Q!{I$!+?Y'!&`A+P!uL$!&`A$!vK$!+HF$!#@;+!#@/M!&`A6O!#@2+S=~O7!zQ%!+L=&6p!#4$$1C!xQ$!tx%3S>!#~o$!#IN$!$44+6y!+6z-!sh&!+@~%VO2!sq%7!/q0$!+BU$!+2V?!+?P$!&Q\&R!+2G9TO2S>1!+2G@>1!+Jp/!th'p!'+m&U!tk'!'Q'$!s@%V!u,&S>!'ru/79!'ck&f0Q5MQ3!'p|&>!'pa+!th%W!s'$!'c#&!s>,!t#&3!tV0!sS&!'cY-Q6s!tV/Q4[!sg'O2!'UX$=!u#&!'n5$!'S+%Q4eQ7n!'S#6Q7oQ79!'Rz'!'Rp%!~k'0!s+'!#3=07f0!%u1%1O:!s:$IQ1OQ>0O1S>3eQ>3f5f7!$3{%3b!#L$$Hp!&v='!#nb$`!{P+T!s<%8p+02H!#6i$aQ1b!sA$f8!#Le$!#~c+!&z:&!sA$S>4O1S>5!#k<$>5!/aV9!sL%!&pB%>6!/Zj0>4O!/Ty0!s7%!-yo+!t6$7!+1r'!#o0$s!sM&sQ!sA4u!sA&u!sA5w!sA&w!sA+!#qF+!uc'y!tD+!$}R+O!$}Z-!v8$Uf9!v8;!sA$S>8O1S>9!uj&9!v8;!sL$:!sL&:!v828!v838!v81!t6$;!v858!v8&;!v858!v8&;!v858!v8&;!v84!uc&y!tD+!v83!#D[F!#::%<a!|{&f:!#PF0!#7V?!#:/$!#7V>UO!#7V%!+9s$!#7V+T!#7V,!#8E%+02L!#7VkS!$XE2!y6$Wf;!y6;Xf<O2S><O1S>=!xh&=!y6;!sL$!,|T%>>!y62<!y63<!y61!t6$?!y65!-`M%!sA4u!sA&u!sA5w!sA&w!sA+!y6-!uH$!y6+<!y66!v#8Yf=O2S>@O1S>A!uY&A!v#;!sL$B!sL&B!v#2@!v#3@!v#1!t6$C!v#5@!v#&C!v#5@!v#&C!v#5@!v#&C!v#4!uH$!v#+=O!/rPB!|5>fp+02ZO3f>!|5N!'DH%!|5>YO2S>D!|8%!'5E$!|8,X!|8-!}#&!|^$!|8kW!|83!y$4[!02Z%>E!xW&E!x}:!sU%\f@O2S>FO1S>!/x~%>G!y12!/xX2>!/xX1!sh$H!y15!/xX%!sA4u!sA&u!sA5w!sA&w!sA+!y1-!tz$!y1+@!y14!uW8]fAO2S>IO1S>!/w'%>J!uW2I!uW3I!uW1!sh$K!uW5I!uW&K!uW5I!uW&K!uW5I!uW&K!uW4!tz$!uW+AO!/sx@!{`=!#L'$B!za%^O3fB!#P=1f0!vH6_f!#x^$>!-%}%>!/ys1!sL%`fDO2S>M!vQ3M!vQ1!sK$N!vQ5M!vQ&N!vQ5M!vQ&N!vQ5M!vQ&N!vQ4!t]$!vQ+D!vQ2!u//afEO2S>O!u/3!s7$r!tv3!s<$t!tq3!s<$v!tl3!s<$x!tg2!t=$Q!04~-!x/TF!#Z''fF!#4pM!'nq$!#4p>aO!#>#%!&yz$!#4m+`!#4m,!&z&-!#4mj_!#4m2!wc'cf!+qS%!w`-!s@%dfHO2S>P!yu1!s:$Q!yu5P!yu&Q!yu5P!yu&Q!yu5P!yu&Q!yu4!tL$!yu+H!yu/!tz6efIO2S>RO1Q!02E3!s<%!02=2!s<%!0252!s<%D!tZ2!t+$Q!01|+!yfTJ!xc%fO3fJ!yfN!+I2$!yf?e!yf'!'<e$!yf,d!yf-!zU&!':8%!yfic!yf3!wV1gf!+oN%!yO,!s7$!wa2!sS%hfLO2S>SO!+Po-!s:%!0+}4!sM%uQ!sA4w!sA&w!sA+!x0-!t1$!yd+LO!/uM:p+02ifMO2S>UO1Q!01#3!s<%!00w2!s<%P!tB2!sn$Q!00f&!yJTN!xG%jO3fN!yJNf!y,$!yJ?i!yJ'd!x7&!yJ'h!yJ-!z9&!yp$!yJkg!yJ6!w>-kfO!yJ%!xr,O!yJ4!$a'%2lfPO2S>!0-m%!sV'!s:$W!y/5!0-v%!sA'!wk-!sn$!y/+PO!/va8p+02mfQO2S>XO1Q!00#3!s<%Y!t&2!sX$Q!0/n$!xmTR!wj%nO3fR!xmNj!xP$!xm?m!xm'h!wZ&!xm'l!xm-!y\&!y;$!xmkk!xm9!v~'of!-{>%!x=,S!xm4w!sS%30!0/l&!/ta+!-{V%!wH/!sM%!xL+TO!/wz6p+031fU!su$!0/</!s?+Q2`!%0mH!x/0V!w+$32O3fV!x/N!&~q$!x/>3!-Vs&!'0v%!x/+3!'o6-!xv&!xU$!x/ko!x/9!vc'3fW!wZ3W!wZ64fX!wZ-XO!+J$+:<Q1!|7U!'tW$36O3fZO5S>Y!w1K!&kU%!w1-98!ve$!ub&!vu'4!vu-!wd&!wC$!vuj33!$kC4Q!'N\D!u{1Y!u{%5O3fY!z'M!&uB%!ux-:=p!'#1'!ux,3!ux-m!z8,!uxl2!#mL,>ZQ9;Q1S!$#uN!$#H05!umD!&[u$p!|r6+03;!0,z%!&BB&!&Rx'!yD'!uj\!t3$<kO2S>[!$1L'!%ghE9DQ1UQ9DQ9BO2S>\O4S>]!$_x$>^p!&IB-!&I34!y<0!#~h$3;!%wi=!$&M=S>_!s1$!'HI7!},,!'HI,>Zg03ff!sP%!&gI&!tQ$4p!-dB&L!wn%!w+&!+ek$[p,2SCfep+01K!sf%!zzE!zw,!zefp!'HT'Yf]fXfRfMp+02bO]Q9<Q>_!zYZ6!zYD!&\|$!zY:<f`!zY34!z^-!zY]!zN9S>`!zQ+!z#%9!%nc39!%nc6!z30`!z3%<O3S>a!z6,S>b!z9K!#8aS\!tA%8O3f!$%a,!'@pK!wz18!wzD!&X{$!wz:>fb!wz36p!&p='!wzt!ww2!&H='!&H-4!vP0b!vP%>!~xQ!vgQ9!vgD!&VI$!vg:?!0:R%5!vg,7!vl-!vg~!z}$!{`4<!{`D!+%d$3?!vsO!{RF>af`!{<-!'8IA!wJ1;!wJD!&Sx$!wJ:Afe!wJ$7!wJ,9p!#4d-!wJ~!&Cp,!&Ca4!w>0e!w>%A!w>I!vVH<!vVD!&QF$!vV:Bff!vV$!&Gu&!#3;+!v[$!vV~!z?$!zz4?!zzDf!vb%B!vbG!#7FSd!t'%@O3fd!{0-!'228!wO1>!wOD!&O6$!wO:D!0>I%!&Cy&!{R$!#4$-!wO~!&=d,!&=U4!v>0!+2T$3DO3S>c!wF?!vH??!vHD!&L_$!vH:E!0@x$!&A['!~y,!vM$!vH~!z6$!zq4B!zqDi!vT%E!zq?!#6]Fcfh!zS-!''Z/!w$1A!w$D!&H?$!w$:Gf!'aW$!&?C&!&NP'!w2%!w$~p!&9B-!&934!vt0k!vt%G!&<~KB!v4D!&Eb$!v4:H!0DI%!&<}&!~0,!v9$!v4~!yS$!z64E!z6Dl!v@%HO3S>df!&:iV>df!$J5,!&{3&!vr-D!vrD!&C?$!vr:Jf!'Wx$!&:e&!zS$!~_/!vr~03G!vr4G!vrDn!vr%J!&8T:E!v/D!&@q$!v/:Kfo!v/$!&8S&!}a,!v4$!v/h1!v/<H!&7~3!s8+!&7t-!v/0!,[2$3K!&68R!sk0p!sk%LO3fp!z--!&tz%!vw$G!vwD!&>a$!vw:Mfq!vw$!&4P&!zS$!~Q/!vwf!&4S9!u'@J!u0%!u'9Nfr!u'$!&4R&!|],!u0$!u'h!&4U7!x}%Lf5O3S>e!y$0L!&3}&!&3s-!x;&5Vp!&/\$!&20'>f!x|Vt!x|%PO3ftO5S>g!y#+!&0I8!t|%K!&/q3!s8+!&/g-!ty'Xp!&4'%!&,|/>eQ>f!#\24g!#c?K!&;Y$!x>:P!0O-%!&,{&!zn$!~q/!x>f!&,~5!v>%N!&,N3O!&,N&!&,D-!wP0v!wP%R!&'`9P!&'`&!&'V-!sg0w!sg%S!&%rN!sg0x!sg%TO3fx!#gfMP!uV$!wM:Tfx!wM$!&$2&!w},!}G$!wMh!&$5;R!&$5&!&$'-!ui&!%}Q$V!%~@-!%~6-!v70{!v7%W!%|RL!t3'!{`$XO3f|!voNT!x5$!vo:Xf|!vo$!%zc&!wG,+03N!voi!%zf>!v70~!v7%Z!%y&%!%vz3!v#,]!s6$O3S>hp!%w5%ha!sT%!sO$3]!,'r$!%^i,Q>h!%^j51AO2!#s$Up!0>Q$S>ip+03]O3!s7%!w[M!%}7$!w[-98!%]V-U!x#0!wJfC!wJ/pB012LQ<jQ<k!vr,ap!%[@$S>j!v7$!x|%!z1$W!&$u&!te-!&7G'g03jZ!#w5%<kQ!%_0,<k!%_0-<kO2O3S>k!%_3'5L!s+$!$|?+cO2S>lQ3aQ<!'y100Q!%_M,>i!%_C&Q!,Jr1!sz'!sK$!%`:%]!t#&!sv2!sk+4!$Zw&aO2Q>lg03k4!sY%1O6Q1EQ>j!sh&g03k!~E$\!vP+,!%^J%fxf1f2Q!%]x$!#7[$YfB!%]E8:f6!%2>'>^Q1]Q<w!#qL%!%Sd'>^!%S4->]Q=8O3Q=9Q!%R9,>]Q!%Q],>]Q!%PZ,>]Q!%PK,>]Q!%Oo0=D!s:$!%Nm->\!%Nm0=G!sI$!%Md-9D!%Md,9D!%MX/9D!%ML,9D!uF$!s~':O3S>mQ!%Lp7>\!%Lh%>m!sc&>\Q!%L:33!|u$h!$Eg$nQ!%L:<B!%L:1>\!%NC/>!%\S$Sp!%Ks7>!1SO%>n!%Ks;3j!t\$O2O!tC-A!%Ks4!ux+!wD&SO3Q!tK&!$oL$1!sC,!#w:,!%JV/>\!sj0!sM/!%JH$!sw0!sP->]!%t~F!-pL+!-xq5!/<a$3mPS>p!s1%n9!tJ$BO2S>q!-x[,>rO!,I7;!%3\[!%9{@!-w`$VO2!%Jd0!,C194O6!/8T\<Q8{!%KgQ!s+/!%BS'!+Ji45!s+1!s>+!-E,$!s$<S>sO2S>t!t&&9A!#6R$ug03nbS>v!tE,!wq%wQ5EO3O3Q>w!%N41!%BAOCi3B4__p2!z&$B!yU0!|N%4Vf1!-vg&af4!%7M$!+Z&%!%R1%!s%$>s!u'$S>xQ68Q9B!01]%9BO2f!0/k'!%Bu9C!}n$Bf!%gI%!#7=%Q4Y!%C'/scf4p,2SC!%M%%!%8@<>o!$rj$!%NOH3gp!%5r%!/x4$R!%NO&p!%NIf1!%NI0=YQ!%M`5=[n21!%M$GS>yQ!%EH$Q!%EC$!#:3'!%EC0!#:'0!sB%=aQ>yQ!%Aw$Q!%Ar1Bp+03FQ!%Am$!sz+!sm$!%Ah-9D!%Ah+>!,7:$>zQ!%AI7>zg03o!0t\'!%AI+!%@XI!/-?9>p!s+$qQ4{!#4Y%!#4V'!sX2tQ!#4r5!#4t~!#4t$b!tn$uQ!}j%>wQ7hO3O3S>{!+fY/!,UzL>{!~C$!%BH'!#5JZ!,Q}D!#6r,!%D&D!+kF'!/Fma>t!v6[t!#7/9!#6{&3v!#6d4|!%QC-!#6&KQ!#5h-1UQ!#5;'1!{i%}f!%Jf->}Q9B!#Wg+90!%FH$!#63&!sk$>s!/-:%f2!#6<%!ti$2!#6$<f0!#5Z$6f5!#5\$4!#5\A!}h&@!%^A$h!+TD$9@!t7+eO!%@c$!%Fj-Q!%Fe$>^!%Fe61AO2fWO6i3C3TRNpB213!%Z5$9p!%CT0!#4l$!%B$3p!%CN0!sL?!%CH'1!sL:fH!%CH;0!sx8!%CB20!%B$G0!%B$G0!%B$G!sL8!%Ax30!%A+g!$@52>`O3Q!$5]L!s-&!%@/K!#UE/[!#UE$7O3f!,$&,!%>ZB34!s]$2>O6i3D6ECONCn!v@$Di3E3_H!zl%E!yUCi3F3_H4!sS$F!sSEG3_H3!sS$G!sSEH3_H!#<w$H!sSEI3_H1!sS$I!%FW6!sS1J3_!/I`$3J!sSC!s+$\!syEK3MS!v_%K!sS?212Pi3L3GMn!~0$Li3M2NE!s2$M!xj4!%;i=79O1Q=wQ!%99R!%6z,!%>M9!%=F$a!t[O5w!zK&3O2S>~!#Z|'2NO2!#OL$!%=b2>~p!-X^%3O!-P+3!&u0;!-DO%O2S?!-?n0?!-?n0!&wY'?!-?n6?!-?n,?3Q?!#92$?3O4S?4O2Q?1Q?!-?n?!&nG$2N!-P+r!-O:%!#bB5!$[%&!0]?&!%=4%!$[%+!0]?,!-hN%p+02E!#^5]!$Ux0!0]s/!yV%!%7e/!s+$0!%Iq$!%<F&!wy%!s'$I!$V>$!%;b&!%<M,!s9%!%<E@!sK+!%<J,77!z_S!sk'!zZ'L!zZ2p!%0S'!zP5!&y#;!sX'2S?!'N80?!'N8/fc!zP+!'N56?!'N5,?8Q?!'N5$?8O4S?9O2Q?6Q?!'N5>2M!zP%L!zPs!%D3'!zP<L!zP'!z4%!zP,K!zP-!-_\%+02C!zPlJ!#j-1!#b^$!y9'2O!&'[&!ze0!&Sh&!%L?%P01!&[Z%p+029!%cc%Xi3N2o0pB213!-%@$Sp!#PR+SQ!%B,%U!%F1%!#F''!s=%V!s=&OQ6W!&K;&S?:!s7$YO!%DC'Z!-?L$?;!%Bb%?;!sH$\!sY'g041D!#9@$!-kv93O1ypB013O!tf$O!tX&?:pB1!s;$112OQ6`!s~$aO1!#^O%5gQ!#kpF!xl,O5S?<!yHL!-e7'!#kY+p!-r>'!y4,G!y4-!-r/$p+02?!y4lF!#kp5!$_aCp!-nT+!$fUL!{=+!|115g!{}%!/^:$!uo,F!uo-!uj&+02>!uolE!uo,S?=!$_XP!#F=$4!~t^!#5g,O2!$Ji$!|o%!~`i!#qA+p!~`2!#\#$!$]z>?>!s1$!$]z7!{F,!$]z,?=g041e!sP%!y0'!u>$Gf{f^!v>%!#<X&6p+01nf8f]f9f7!y@Ip!y5+p!x{ep!$]n'!w6$5OYQ9<Q?>!xgN!$e5C!-q@=!-t3,!xg1!-q+h!xg1!-q+,S??!xjC!#5BH!-y9%!$\BP!vV%7!vVD!%Yc$!vV:!%IP$!vV3!#46$!v`%!vVkM!|?G!ufE!$^vC!%KR+!uf7!%B]$!uf$4!uf,I!uk-!ufkN!ufE!y3I!#K=%!$Z9G!vB%:!vBD!-ri<!-u\,O2!$R,$!vB%!-rRh!vB1P!vB?!uU<!$\\C!-d[+!uU7!-k&'!$\_$!uU&L!uZ-!uUkQ!uU=!xiI!wP&!$Wr>!v1%=!v1D!%UD<!%LR'!v1$9f5!v1'!%U0h!v11S!v17!uD3!$Z+C!,\?+!uD7!,;+$!uD$!$Z/$!uD$O!uI-!uDkT!uD5!xGI!tq&!$Uf5!ux%@!uxD!-mr<!%C+'!ux$!+&K$!ux$!-m^h!ux1!-m^-!$G\I!%SX=!,_n,S?@!$Wk/!%SDi!u41!%SD,!#Bx6!x%8!,a7%5S?A!#C>5!$-s$>D!#LU6!sW,!vAD!,C/'!$8j,!$Wa+!{e'!~0&!v&iX!$8m:p!%Ir/!th&+02U!wd;+02OQ>!s^$!#3I-!#?>1!#Bx'OGQ?@p+01cO6fA!#lY+!|^%f!#kk~!#kk~!#kk+!#LH&!#D\D!s-&!#kRIp!#]w+!#kAA5hp+01Q!$$d%!#VO/!#e^9S!#e^Q!/MK$5lQ5zQ5}!#]X-fv!#]U55!%{J0?B!#]F/Y!#]F'C!#]F55!%{J,?DQ?C!#]F$DO4S?EO2Q?BQ?E!#]F>C!#]F$B!#]F3!/bg2!#]WB6>O7e!/Vb%CfvO2!$+g'!&#WM!/HM&@!&+l$!th$!,yw25iO5O2S?!0il%!/Vr5!#aF$!04Z&S?GO1S?H!#bN+A!#bN%!/O|'?H!&$r5M!v=&!/Cn3!t#&4S?I!/O|Au!x\6?!'I-0?J!x\,?F!xX&K!#bx6!'I#,?LQ?!1r[$?LO4S?MO2Q?JQ?M!xX?B!xX%A!xX4?I!xXQ!/WT,!/W3&!#bj2A!#bj&!/W8$!#Yk+@!#Yk,!#`y$p+028!/WT7?!#Pk-NO7eQ1p!u}$f2!&0W5!0aZ<!#U0,!0aZ,!sx$i3P2H!&D~$P!s+$0i3Q3EMb!s3$Qi3R4AI1R!s4$RpB013Ji3S4SCR!#tc$Sf!#ueA!s+$!#tcET3LI!sy%T!#tcA!sy%8!s+$9!s+$:f?f1f5f7f6O9f]!'1JX10!'1J;43!1#qO!0o+-!0p27!0zi$!yK41j!yK&!1-+%!yK+1i!yK,1!&a7+a!0wP7h!#=P01!w&'2Q3~!'3/2!'7l$!vt'212:!vz/!xIH!&HXC!s+$!&HR7!#<5&2127i3U4H!1Gc%3U!sZ$5!tN7!sZ1V3UNK!sY$Vi3W3SC!yX%W!u0Ci3X3AI!{6%X!zZEY3GMg!sS$Y!sSEZ3H!2%F$3Z!sSE[4Hmem!sT$[!vgH3!vg?!sL+4!w5C!t@$!{u%\!vKE\2G!#AD$!sR+!&La<]2G!$29$]!utE^4Gpos!sT$^!~SCi3_5ECON!t'%_i3`3EFB!s3$`!u8Ea3ES!s`%a!sSEb3EL!uf%b!sSEc2E!&Pu$c!sREd3MWY!sS$d!v;Ee3RF!sS%e!sSEf3RA!sS%f!sSEg3MS!sS%g!w<BPi3h3PE!sS%hi3i3ST!s3%ii3j3FR!s3%ji3k3MI!s3%ki3l3M!s@&l!tB$!#uN%i3m2H!vK%mi3n2G!s2%ni3o2HA!s2$oi3p2T!}O%pi3q4junk!s4$qi3r2a!zw%ri3s2a6!s2$si3t2a!$2A$ti3u2a2!s2$u!tB$qi3v2t!#3\$vi3w2t!u|$3wi3x2m!tr%!'AM$Ki3y2g!sb%yi3z3st!sE%zo").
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
