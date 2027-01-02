(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import F_malloc_free F_malloc_fast F_malloc_enframe MallocTree MallocFacts_A MallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Export Malloc_fp.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.Plain Require Import RMallocRep RMallocTree RF_enframe RMallocKit_A.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Plain Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RMalloc_fp () := KReplay.lz_vm "#$y9C;9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5Plain:RM!sE&p7CANSEC1=rregion_factsC47Corelib4Init9Datatypes3fstI!sC+7Numbers7BinNums1N00!sD>Z!sD/!t#$5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive!sKI3C9!wAySpec6!w:%6r_base!v#82eq!u~>6modulo!v&@1!sd<3add!uU~!uU';round_up_pg!t=~!t='5r_len!t7z3Lib8RunConst4ATOP!zb>t!x@9or00!z9G1!y#:x00I45stdpp9bitvector;definitions2bv!t0?1N02!v=~3Mem5wr_atC:!#4d~lain4PImg5psegs!{L=sub!ue~3Mem8bytes_atK!#5{:4list!w=|!{`&9!s,%Rep2b8C!y9@;bv_unsigned!u'B1!u'~loc@F_m!sB%enframe3rdv!tA~loc:!s,%Tree3mem!t;~!t;18pans_mem!w8=prod01!#<Z<snd!{O=mul!#8X?!#:jz6Common7RunDraw:atop_range!{V~!{V0<conc_!#@=$'!v?<Amul_nonneg!s,&K!#<a:1!#:G~!#:G%4conc!t6~!t6':get_strideC4!v9&9micromega9SatDivModCZ_mod!v?1I!sW5:ZM!s1';!w#%!u,$!#CO3!#3N20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<6option02!v{<8B!uI&C!yl@CZ!sT$Checker_sou!wX?bool!#@|-!sF81!t@A=!t@0C!zH<4findC!#3:66eq_i!#7B=?mul_add_distr_l!sO<7mul_1_r!#Ar~!#Ar$!#OX&Rep5rmrep!tA~!tA5;!#Pk%s_wf!tG~!tG59!ub$_ctx!tE~!tE5=!tE%globals!w1~!w17!tI$area!tG~!tG6<!uj&roup!tH~!tH=shadowI!#<Q~!#<Q$7cellval00!#=f~!#=f%9cell_read!#>{~!#>{/!vf$K!vf~!vf3!#K;~loc=!#K;'free9wr_at_subK!#@}L2!#<aC5Psatz06!sOK!#<i<3nat!sEC1!t5K4!#>C=3Pol!sp8!u|;1!#C[?3!sD@!#@fE5!#@fH!spF!#A1E!v77!#C=2!t_J5!#5D~!#5D3Br!{#%!#W+$exist!#?F<div_mo!#@T83no!s`=3div!sC<=mod_pos_bou!#A==!sM$neg!sM25!vX$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#O074True!#3R{3Lib9LiaTuning9zify_done!#F&;:comparison!#fR=7!sL%e!}<N3!~1C2!sGC3!#3DJ5!sOK7!|\F!sJG6!#d475False!#Q&=3nat00!#Y?;6length!#jw<to_na!#f?8!yl%0!|P89!tf$_ind!#VY9x!#:y~l!#Xc+_fp;grp_hdr_cov!#MV<prod00!#AZ~!#AZ%4ghdr!wx>!#PN&0C3!#c@$4base6lookupI!s:'gma!s'%!#BI~!#BI'4aptr!t^'9decidable;prod_eq_dec!#e>&7n!#_V$1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!vB$;gmap_!v`%!vL~!vL'8s!#Ib%!#UzC1!#;f~!#;f38rstatics!{L~!{L'6!#R5$!#J#~!#J#+s!#cy%s!t;~!t;';ranges_free!#O2~!#O25ef_reserved!#gw~!#gw-5lr_lo!#5l~!#5l&area!yD~!yD,7s!#UY$!uK~!uK'5rkind!uL~!uL,6r_kindK!uK~!uK13!#>r;:mod_divide!#?><!sF&!#>[68!#az$_r!#i?';setoid_ring<Ring_polynom!#Kx%!#i>+!sP/:!tB%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL4!sPL3C!sPD>mk_monpol_l!#Lb>3opp!sC=eqb!#HZ<quotrem!wXE3Mon00!sNFPol!w~:!sN2eq!sLE:norm!wy%!#GqE!zy=6of_na!v`>pow!zr3Peano2lt!#Mt}3Mem3mrd!t1~3Mem2w!#nP+5Lists4List9nth_error!#IB73and!$5s=>pow_pos!#vG%!#3<<pow!#z+'!x14!#WI17!#nZ5;ZifyClasses;rew_iff_rev!sQB5mkre!#nF34Znat5Nat2Z6inj_lt!smB7!t@&!so>9i!u{+!taDa!}`5!sp-8inj_succI4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!#O}>3app!z'~3Mem<!$2J&_!t:}!#cl7;!tG,t!tF~loc;!s,%Kit_A:b8_of_byte!$E[~!$E[;:rrdv!sb%!w3~loc=!s,%Facts_A9mf_activ!tD~!tD5;fact!tF~!#AH2stri!#Pg~!#Pg&;m_sizeclas!#LY~!#LY&<get_meta_re!$0o~!$0o&4optr!wv~!wv+m_memI!zO~!#\m-7slot_ok!#I}{!t@4>free_!tE$addr!}0~!}048mf_gmeta!tC~!tC4:!~M$!tE$!#Q`~!#Q`&meta!x;~!x;/Rep9!}7$slot!|$~!|$'7m_avail!t9~!t9-free!#}R~!#}R'm_last_idx!t<~!t<-freeabl!#9r~!#9r&8m_maplen!#UP~!#UP%!#i0$!#Ia<7testbit!#?G~!#?G3sstart_of!#:?~!#:?&UNIT!yY~!yY+size_!#=}~!#9&4lowbit_!x1~!x1-!#H_+ast;!tI&pow2!yr<4land!yo~!yo4=mf!}~$_clea!#RX82or!$LO~!$LO'2IB!up~loc<!s,%Blocks5block!#U_62In!tV~!tV38blk!#;>~!tB<!#Aj~!#Aj$!u^6iz!#ta'!#r{%;from_!s2%!#TW;2id!$c#?1!|A~!|A47mf_hdr0C<!{yy!#R??9FASTFACTSAr!#K~-_st2!}Z~!}Z';m_set!#At$K!#7Z~!#7Z,!#Jx'!#=%<Dmul_le_mono!$W8&!$MK<Bdiv_lt_upper!$3b%!vY~!vY&7s!~E$s!zi~!zi4Amf!tC%_complet!#ni<=add!va+r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Notation RMFACTS := (@MFACTS_g _ ref_reserved).

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Lemma rreserved_disjoint2 : forall b n, ranges_free ref_reserved b n = true -> 0 < n ->
  (b + n <= 0x10000 \/ 0x21000 <= b) /\ (b + n <= 0x21000 \/ 0x94000 <= b).
Proof. intros b n H Hn. pose proof (rreserved_disjoint b n H). lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma wr8_comm p q v w st : fst p = fst q -> snd p <> snd q -> wr8 p v (wr8 q w st) = wr8 q w (wr8 p v st).
Proof.
  intros Hf Hs.
  assert (E : forall (a b : aptr) x y s, fst a = fst b -> snd a <> snd b ->
     wr8 a x (wr8 b y s) = set_shadow (<[fst a := mkShadow (<[snd a := (Z.land x 255, s_tick s)]> (<[snd b := (Z.land y 255, s_tick s)]> (r_cells (get_shadow s (fst a))))) (r_hav (get_shadow s (fst a))) (r_havp (get_shadow s (fst a)))]> (s_shadow s)) s).
  { intros a b x y s Ef Ns. unfold wr8 at 1. unfold upd_shadow. rewrite Ef, get_shadow_wr8_same. cbn [r_cells r_hav r_havp].
    rewrite s_shadow_wr8, <- Ef. change (s_tick (wr8 b y s)) with (s_tick s). rewrite insert_insert_eq. reflexivity. }
  rewrite (E p q), (E q p) by (congruence || (symmetry; congruence) || auto). rewrite Hf.
  rewrite (insert_insert_ne _ (snd p) (snd q)) by exact Hs. reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)

Section ENFRAME.
Variables (st2 : mstate) (m4 : mem) (g b : aptr) (r : region) (k n off : Z).
Let mr := get_meta_rec st2 g.
Let stride := get_stride mr.
Let B := conc st2 b.
Let P0 := B + 16 + stride * k.

Hypothesis MR : rmrep st2 m4.
Hypothesis TK : ticks_ok st2.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st2) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis K0 : 0 <= k < 32.
Hypothesis SPAN : snd b + 16 + stride * (k + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis S31 : stride - 4 - n < 2^31.
Hypothesis NOGRP : forall b' gh, (s_groups st2) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * k - 4 \/ snd b + 16 + stride * k + stride - 4 <= snd b'.
Hypothesis OFF0 : 0 <= off.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : 16 * off + n + 4 <= stride.
Hypothesis Q16 : (stride * k + 16 * off) / 16 < 65536.

Lemma rconc_b : B = r_base r + snd b.
Proof. unfold B. apply (conc_region' st2 b r Hr). Qed.

Lemma rsk_nonneg : 0 <= stride * k.
Proof. apply Z.mul_nonneg_nonneg; lia. Qed.

(* [comment removed for export] *)
Lemma rwr8_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o < snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 256 ->
  rmrep (wr8 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) [b8 v]) /\ ticks_ok (wr8 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr8; exact TKx].
  apply (rmrep_wr8 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr16_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 2 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 65536 ->
  rmrep (wr16 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le2 (wz v))) /\ ticks_ok (wr16 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Ho2 Hv. pose proof rsk_nonneg.
  split; [|apply ticks_ok_wr16; exact TKx].
  apply (rmrep_wr16 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

Lemma rwr32_rep : forall stx mx (o v : Z),
  rmrep stx mx -> ticks_ok stx ->
  s_regions stx = s_regions st2 -> s_groups stx = s_groups st2 ->
  snd b + 16 + stride * k - 4 <= o -> o + 4 <= snd b + 16 + stride * k + stride - 4 ->
  0 <= v < 2^32 ->
  rmrep (wr32 (fst b, o) v stx) (write_to_mem mx (wa (r_base r + o)) (le4 (wz v))) /\ ticks_ok (wr32 (fst b, o) v stx).
Proof.
  intros stx mx o v MRx TKx ER EG Ho Ho4 Hv. pose proof rsk_nonneg.
  apply (rmrep_wr32 stx mx (fst b, o) v r MRx TKx); cbn [fst snd]; [rewrite ER; exact Hr| exact Hk| lia| lia| |exact Hv].
  intros b' gh Hb' Hf. rewrite EG in Hb'. destruct (NOGRP b' gh Hb' Hf); lia.
Qed.

(* [comment removed for export] *)
Lemma wr16_wr8_comm p q v w st : fst p = fst q -> snd q <> snd p -> snd q <> snd p + 1 ->
  wr8 q w (wr16 p v st) = wr16 p v (wr8 q w st).
Proof.
  intros Hf H0 H1. unfold wr16.
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma wr32_wr8_comm p q v w st : fst p = fst q -> snd q + 1 = snd p ->
  wr8 q w (wr32 p v st) = wr32 p v (wr8 q w st).
Proof.
  intros Hf H1. unfold wr32.
  rewrite (wr8_comm q (aadd p 3)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 2)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q (aadd p 1)) by (unfold aadd; cbn; lia || auto).
  rewrite (wr8_comm q p) by (auto || lia). reflexivity.
Qed.

Lemma renframe_mrep :
  let res := enframe_at st2 g k n off in
  rmrep (fst res) (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16))
  /\ ticks_ok (fst res)
  /\ conc st2 (snd res) = P0 + 16 * off /\ fst (snd res) = fst b /\ snd (snd res) = snd b + 16 + stride * k + 16 * off.
Proof.
  pose proof rconc_b as CB. pose proof rsk_nonneg as SK.
  cbv zeta. unfold enframe_at. fold mr. fold stride. rewrite Hmem. cbn [default from_option id fst snd].
  unfold aadd. cbn [fst snd].
  (* [comment removed for export] *)
  set (stC := if negb (off =? 0) then _ else _).
  assert (PRE : rmrep (fst stC) (renframe_off_mem m4 P0 off) /\ ticks_ok (fst stC)
                /\ snd stC = (fst b, snd b + (UNIT + stride * k) + UNIT * off)
                /\ s_regions (fst stC) = s_regions st2 /\ s_groups (fst stC) = s_groups st2
                /\ (forall q, conc (fst stC) q = conc st2 q)).
  { subst stC. unfold renframe_off_mem. destruct (Z.eqb_spec off 0) as [E|NE]; cbn [negb fst snd].
    - subst off. rewrite Z.mul_0_r, Z.add_0_r.
      split; [exact MR|]. split; [exact TK|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity.
    - (* [comment removed for export] *)
      rewrite (wr16_wr8_comm (fst b, snd b + (UNIT + stride * k) + -2) (fst b, snd b + (UNIT + stride * k) + -3)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep st2 m4 (snd b + (UNIT + stride * k) + -3) 224 MR TK eq_refl eq_refl) as [M1 T1]; [unfold UNIT; lia| lia|].
      destruct (rwr16_rep _ _ (snd b + (UNIT + stride * k) + -2) off M1 T1 eq_refl eq_refl) as [M2 T2]; [unfold UNIT; lia| unfold UNIT; lia| lia|].
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + UNIT * off + -4) 0 M2 T2 eq_refl eq_refl) as [M3 T3]; [unfold UNIT; lia| lia|].
      unfold UNIT in *.
      replace (P0 - 2) with (r_base r + (snd b + (16 + stride * k) + -2)) by (unfold P0; lia).
      replace (P0 - 3) with (r_base r + (snd b + (16 + stride * k) + -3)) by (unfold P0; lia).
      replace (P0 + 16 * off - 4) with (r_base r + (snd b + (16 + stride * k) + 16 * off + -4)) by (unfold P0; lia).
      split; [exact M3|]. split; [exact T3|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  clearbody stC. destruct stC as [stc p']. cbn [fst snd] in PRE. destruct PRE as (MC & TC & -> & ERc & EGc & CONCc).
  cbn [fst snd].
  unfold renframe_tail_mem. cbv zeta.
  (* [comment removed for export] *)
  set (po := snd b + (UNIT + stride * k) + UNIT * off).
  assert (Epo : P0 + 16 * off = r_base r + po) by (unfold po, P0, UNIT; lia).
  assert (Eq : (P0 + 16 * off - B - 16) / 16 = (po - (snd b + UNIT)) / UNIT).
  { unfold po, P0, UNIT. f_equal; lia. }
  rewrite Eq.
  assert (QB : 0 <= (po - (snd b + UNIT)) / UNIT < 65536).
  { unfold po, UNIT. replace (snd b + (16 + stride * k) + 16 * off - (snd b + 16)) with (stride * k + 16 * off) by lia.
    split; [apply Z.div_pos; lia| exact Q16]. }
  (* [comment removed for export] *)
  rewrite (wr16_wr8_comm (fst b, po + -2) (fst b, po + -3)) by (cbn; lia || reflexivity).
  destruct (rwr8_rep _ _ (po + -3) k MC TC ERc EGc) as [MD TD]; [unfold po, UNIT; lia| lia|].
  destruct (rwr16_rep _ _ (po + -2) ((po - (snd b + UNIT)) / UNIT) MD TD ERc EGc) as [ME TE]; [unfold po, UNIT; lia| unfold po, UNIT; lia| lia|].
  replace (P0 + 16 * off - 2) with (r_base r + (po + -2)) by lia.
  replace (P0 + 16 * off - 3) with (r_base r + (po + -3)) by lia.
  (* [comment removed for export] *)
  unfold set_size, aadd. cbn [fst snd id].
  set (rsv := snd b + (UNIT + stride * k) + (stride - IB) - po - n).
  assert (Ersv : P0 + stride - 4 - (P0 + 16 * off) - n = rsv) by (unfold rsv, po, P0, UNIT, IB; lia).
  rewrite Ersv.
  assert (RSV : 0 <= rsv <= stride - 4 - n) by (unfold rsv, po, UNIT, IB; lia).
  set (stF := if negb (rsv =? 0) then _ else _).
  set (mF := if rsv =? 0 then _ else _).
  assert (PF : rmrep stF mF /\ ticks_ok stF /\ s_regions stF = s_regions st2 /\ s_groups stF = s_groups st2).
  { subst stF mF. destruct (Z.eqb_spec rsv 0) as [E|NE]; cbn [negb].
    - split; [exact ME|]. split; [exact TE|]. split; assumption.
    - destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + - rsv) 0 ME TE ERc EGc) as [MF TF]; [unfold rsv, po, UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - rsv) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + - rsv)) by (unfold P0, UNIT, IB; lia).
      split; [exact MF|]. split; [exact TF|]. split; assumption. }
  clearbody stF mF. destruct PF as (MF & TF & ERf & EGf).
  set (stG := if 5 <=? rsv then _ else _).
  set (mG := if 5 <=? rsv then _ else _).
  assert (PG : rmrep (fst stG) (fst mG) /\ ticks_ok (fst stG) /\ snd stG = snd mG /\ 0 <= snd mG <= 5
                /\ s_regions (fst stG) = s_regions st2 /\ s_groups (fst stG) = s_groups st2).
  { subst stG mG. destruct (Z.leb_spec 5 rsv) as [LE|GT]; cbn [fst snd].
    - (* [comment removed for export] *)
      rewrite (wr32_wr8_comm (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -4) (fst b, snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (cbn; lia || reflexivity).
      destruct (rwr8_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -5) 0 MF TF ERf EGf) as [M1 T1]; [unfold UNIT, IB; lia| lia|].
      destruct (rwr32_rep _ _ (snd b + (UNIT + stride * k) + (stride - IB) + -4) rsv M1 T1 ERf EGf) as [M2 T2]; [unfold UNIT, IB; lia| unfold UNIT, IB; lia| lia|].
      replace (P0 + stride - 4 - 4) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -4)) by (unfold P0, UNIT, IB; lia).
      replace (P0 + stride - 4 - 5) with (r_base r + (snd b + (UNIT + stride * k) + (stride - IB) + -5)) by (unfold P0, UNIT, IB; lia).
      split; [exact M2|]. split; [exact T2|]. split; [reflexivity|]. split; [lia|]. split; assumption.
    - split; [exact MF|]. split; [exact TF|]. split; [reflexivity|]. split; [lia|]. split; assumption. }
  clearbody stG mG. destruct stG as [stg r1]. destruct mG as [mg r2]. cbn [fst snd] in PG |- *.
  destruct PG as (MG & TG & -> & R2 & ERg & EGg).
  assert (KV : 0 <= Z.land k 31 + Z.shiftl r2 5 < 256).
  { rewrite Z.shiftl_mul_pow2 by lia. change (2^5) with 32.
    assert (0 <= Z.land k 31 <= k) by (split; [apply Z.land_nonneg; lia| apply land_le_l; lia]). lia. }
  destruct (rwr8_rep _ _ (po + -3) (Z.land k 31 + Z.shiftl r2 5) MG TG ERg EGg) as [MH TH]; [unfold po, UNIT; lia| exact KV|].
  split; [exact MH|]. split; [exact TH|].
  split; [|split; [reflexivity| unfold po, UNIT; lia]].
  rewrite (conc_region' st2 (fst b, po) r Hr). cbn [snd]. exact (eq_sym Epo).
Qed.
End ENFRAME.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma rpres_enframe : forall (C : Z -> Prop) m0 m4 P0 stride off n k B,
  rpres_except C m0 m4 ->
  0 <= off -> 0 <= n -> 16 * off + n + 4 <= stride -> 4 <= P0 -> P0 + stride <= 2^64 ->
  (forall x, P0 - 4 <= x < P0 + stride - 4 -> C x) ->
  rpres_except C m0 (renframe_tail_mem (renframe_off_mem m4 P0 off) (P0 + 16 * off) (P0 + stride - 4) n k ((P0 + 16 * off - B - 16) / 16)).
Proof.
  intros C m0 m4 P0 stride off n k B HP OFF0 N0 FIT P4 PS HC.
  assert (L2 : forall w, length (le2 w) = 2%nat) by (intros; reflexivity).
  assert (L4 : forall w, length (le4 w) = 4%nat) by (intros; reflexivity).
  assert (HO : rpres_except C m0 (renframe_off_mem m4 P0 off)).
  { unfold renframe_off_mem. destruct (off =? 0); [exact HP|].
    apply rpres_write; [| lia | cbn; lia | cbn; intros; apply HC; lia].
    apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HP| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  unfold renframe_tail_mem. cbv zeta.
  set (mE := write_to_mem (write_to_mem (renframe_off_mem m4 P0 off) _ _) _ _).
  assert (HE : rpres_except C m0 mE).
  { subst mE. apply rpres_write; [| lia | rewrite L2; lia | rewrite L2; intros; apply HC; lia].
    apply rpres_write; [exact HO| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mE.
  set (rsv := P0 + stride - 4 - (P0 + 16 * off) - n).
  set (mF := if rsv =? 0 then _ else _).
  assert (HF : rpres_except C m0 mF).
  { subst mF. destruct (Z.eqb_spec rsv 0); [exact HE|]. apply rpres_write; [exact HE| lia | cbn; lia | cbn; intros; apply HC; lia]. }
  clearbody mF.
  set (mG := if 5 <=? rsv then _ else _).
  assert (HG : rpres_except C m0 (fst mG) /\ 0 <= snd mG <= 5).
  { subst mG. destruct (Z.leb_spec 5 rsv); cbn [fst snd].
    - split; [|lia]. apply rpres_write; [| lia | rewrite L4; lia | rewrite L4; intros; apply HC; lia].
      apply rpres_write; [exact HF| lia | cbn; lia | cbn; intros; apply HC; lia].
    - split; [exact HF| lia]. }
  clearbody mG. destruct mG as [mg r2]. cbn [fst snd] in HG |- *. destruct HG as [HG R2].
  apply rpres_write; [exact HG| lia | cbn; lia | cbn; intros; apply HC; lia].
Qed.

(* [comment removed for export] *)
Lemma rrdv_agree : forall st (m1 o : mem) (q : aptr) r (x : byte),
  rmrep st m1 -> unk_agree st o m1 ->
  (s_regions st) !! (fst q) = Some r -> r_kind r = RKGroup -> 0 <= snd q < round_up_pg (r_len r) ->
  ~ grp_hdr_cov st (fst q) (snd q) ->
  bytes_at psegs m1 (r_base r + snd q) [x] ->
  rdv pans_mem o st q = bv_unsigned x.
Proof.
  intros st m1 o q r x MR UA Hr Hk Ho NG Hb.
  unfold rdv. destruct (cell_read (get_shadow st (fst q)) (snd q)) as [v|h] eqn:E.
  - destruct (rmrep_shadow_read st m1 (fst q) r (snd q) v MR Hr Hk Ho E) as [RD Hv].
    pose proof (bytes_at_read psegs m1 _ [x] 0 1 Hb ltac:(lia) ltac:(cbn; lia)) as RD'. cbn [firstn skipn Z.to_nat] in RD'.
    rewrite Z.add_0_r in RD'. rewrite RD in RD'. inversion RD'. rewrite b8_unsigned by lia. reflexivity.
  - unfold pans_mem. rewrite (conc_region' st q r Hr).
    destruct Hb as (_ & _ & HB). specialize (HB 0%nat ltac:(cbn; lia)). cbn in HB. rewrite Z.add_0_r in HB.
    unfold mrd in HB |- *. rewrite <- (UA (fst q) r (snd q) h Hr Hk Ho E NG).
    destruct (m1 (wa (r_base r + snd q))) as [b|] eqn:EMX; [inversion HB; subst; reflexivity|].
    exfalso. pose proof MR as ((_ & WR & _) & _). destruct (WR _ _ Hr) as (RB0 & _ & _ & RBC & RF). atop_facts.
    pose proof (rreserved_disjoint1 _ _ RF ltac:(lia)) as D.
    rewrite ref_seg_rom_none in HB; [discriminate|]. rewrite wa_unsigned by lia. lia.
Qed.

(* [comment removed for export] *)
Lemma rmeta_chunk_facts : forall st m g,
  rmrep st m -> meta_slot st g ->
  let G := conc st g in
  rw_cells psegs m G (meta_cells st (get_meta_rec st g))
  /\ 0 < G /\ G + 40 <= ATOP
  /\ (G + 40 <= 0x10000 \/ 0x21000 <= G) /\ (G + 40 <= 0x21000 \/ 0x94000 <= G)
  /\ (forall rid' r', (s_regions st) !! rid' = Some r' -> r_kind r' = RKGroup ->
        G + 40 <= r_base r' \/ r_base r' + round_up_pg (r_len r') <= G)
  /\ (exists rid0 r0, (s_regions st) !! rid0 = Some r0 /\ r_kind r0 <> RKGroup
        /\ lr_lo r0 <= G /\ G + 40 <= r_base r0 + round_up_pg (r_len r0)).
Proof.
  intros st m g MR MS G.
  split; [apply rmrep_meta_chunk; assumption|].
  pose proof MR as (WF & _). pose proof WF as (_ & WR & DISJ & _).
  destruct MS as (a & ara & kk & Ha & Hkk & Eg).
  destruct (rarea_conc st a ara WF Ha) as (rga & Hra & Ca & Sa0 & Sa1 & SaL & NK & RaB0 & RaAL & RaC).
  pose proof (rarea_lr_lo st a ara rga WF Ha Hra) as LRa.
  destruct (WR (fst a) rga Hra) as (_ & _ & _ & _ & RFa). pose proof (rreserved_disjoint2 _ _ RFa ltac:(pose proof (round_up_pg_ge (r_len rga)); lia)) as [DA1 DA2].
  assert (HG : G = r_base rga + snd a + (AREA_HDR + META_SIZE * kk)).
  { subst G. rewrite Eg, conc_aadd by (rewrite Hra; eauto). rewrite (conc_region' st a rga Hra). reflexivity. }
  unfold AREA_HDR, META_SIZE, NSLOTS in HG, Hkk. clearbody G.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  - intros rid' r' Hr' Hk'. pose proof (lr_lo_group r' Hk') as LR'.
    assert (NE : rid' <> fst a) by (intros ->; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    destruct (DISJ rid' r' (fst a) rga Hr' Hra NE); lia.
  - exists (fst a), rga. split; [exact Hra|]. split; [exact NK|]. lia.
Qed.

(* [comment removed for export] *)
Lemma rregion_facts : forall st m rid r,
  rmrep st m -> (s_regions st) !! rid = Some r ->
  4096 <= r_base r /\ r_base r mod 4096 = 0 /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x21000 <= r_base r)
  /\ (0 < round_up_pg (r_len r) -> r_base r + round_up_pg (r_len r) <= 0x21000 \/ 0x94000 <= r_base r).
Proof.
  intros st m rid r (WF & _) Hr. pose proof WF as (_ & WR & _).
  destruct (WR rid r Hr) as (RB0 & RBAL & RL0 & RBC & RFr).
  split; [|split; [exact RBAL| split; [exact RBC| split; intros Hn; destruct (rreserved_disjoint2 _ _ RFr Hn); assumption]]].
  clear RFr. Z.div_mod_to_equations. lia.
Qed.

(* [comment removed for export] *)
Section SLOT.
Variables (st : mstate) (m1 o : mem) (g b : aptr) (r : region) (idx n : Z).
Let mr := get_meta_rec st g.
Let stride := get_stride mr.
Let B := conc st b.
Let P0 := B + 16 + stride * idx.

Hypothesis MR : rmrep st m1.
Hypothesis UA : unk_agree st o m1.
Hypothesis Hmem : m_mem mr = Some b.
Hypothesis Hr : (s_regions st) !! (fst b) = Some r.
Hypothesis Hk : r_kind r = RKGroup.
Hypothesis B0 : 0 <= snd b.
Hypothesis IDX : 0 <= idx.
Hypothesis SPAN : snd b + 16 + stride * (idx + 1) <= round_up_pg (r_len r).
Hypothesis S16 : 16 <= stride.
Hypothesis B16 : snd b mod 16 = 0.
Hypothesis SMOD : stride mod 16 = 0.
Hypothesis NOGRP : forall b' gh, (s_groups st) !! b' = Some gh -> fst b' = fst b ->
  snd b' + 9 <= snd b + 16 + stride * idx - 4 \/ snd b + 16 + stride * idx + stride - 4 <= snd b'.
Hypothesis HDR0 : cell_read (get_shadow st (fst b)) (snd b + 16 + stride * idx - 4) = Known 0.

Lemma rslot_facts :
  exists x3 x2 x1 : byte,
    wr_at psegs m1 (P0 - 4) stride
    /\ bytes_at psegs m1 (P0 - 4) [b8 0; b8 (bv_unsigned x3); b8 (bv_unsigned x2); b8 (bv_unsigned x1)]
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -3) = bv_unsigned x3
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2) = bv_unsigned x2
    /\ rdv pans_mem o st (fst b, snd b + (16 + stride * idx) + -2 + 1) = bv_unsigned x1
    /\ B = r_base r + snd b /\ 4096 <= r_base r
    /\ P0 + stride <= r_base r + round_up_pg (r_len r) /\ r_base r + round_up_pg (r_len r) <= ATOP
    /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x21000 <= r_base r).
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#,;Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000p,2stp,2m1g0023S10g002PS1!s6$nS12p,1bO3S13p,1rp,2MRp,2HrO6g003LS14g003gS15g004CS16g004aS17Q!s%Cg005FS18O1O1S19O1S1:O1S1;!s7%<!s,%=O1!s$%S1>O1S1?g005kS1@p,1rO1O2S1AQ!tT$7US1BQ12g007oS1CQ!sJ'Q1?O2S1Dg008OS1EO3S1FQ14Q!u'$8mS1G!sR+g009JS1Hg00;9S1I!t4&1S1JO2S1Kg00<bS1Lp,2rc!tM%M!tM%>KS1NQ1EQ!sP%Og00>gS1PQ15Q1KQ16!uu1>!uN'O1S1QO2!sM$6Q!vVI?AS1RQ!vH%!s$;S1S!uL+O2O2S1TpB1000S1UQ1OQ!th,S!tLO!s%'R!s+'!x#$V!tX?!t^'W!t^0!t['XO2S1YO2S1ZO2S1[O2!wa$AQ1[g00?fS1\g00@@S1]g00@cS1^Q!y?%_O1S1`Q1`Q1\Q!s/34g00AAS1ag00BfS1b!{L'DSS1cp,2P0!uh$!u5$dO2S1ep,6strideO4S1f!si%E0S1gQ!sd&Q1eg00FXS1hQ1`g00G8S1iQ1EO1Q!s9$Q1ig00HcS1jQ1_f!w<$k!sC-Q!s>%!yM$l!s>50O2S1m!zC$IMS1nQ1`O1S1oO3S1pO3S1qO3O3O4!v?$!{Q&ImS1rg00K`S1sg00MMS1tp,1o!~9$g00O?S1uQ11Q12Q13Q1GQ1Gg00O_S1v!s=%!~A'w!sC$6!yn$S1xg00P<S1y!v5+p,3idxO2S1z!yg%{g00PYS1|!xw$!~#&}O2S1~O4S20O5S21Q1kO3!u$+Q1rQ1sQ!tq-Q!tl3{Q1|!ys$!sw%22O2S23O4S24O5S25Q1l!swP23!uK$8!}d$26O4S27O5S28Q1m!so-p,1BQ!~h-Q1wO2O3S29!zN'4!|4$G!yR$!yB,2Q1KO2S2:!sG$MQ1TO2S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2O2O2i202x1pB0120O2i212x2!s4$1O2i222x3!s4$2S2AO2S2Bf0!{y%!t3$FQ1ZQ!s:%!s1$!tG&Y!s:&!s1$14Q1UQ1X!s:&UQ1Xg00Q7!#4g%!uD'!~RP!s%>R!s%:!sA>!s%5!x_&CO1S2D!#3L92E!s?9!s$OQ!#7f-2F!v#$!s8'!v1~!v1&RQ!u:gS2GO2O2g00Rh!#=\%1b!#=:%HrO4Q29g00T]!}t2g00UHS2H!|,$G!{4$1BQ1xO2Q1zO2S2IO2!{v'2P0Q2IO3S2JeS2KQ2JQ!s_$g00Ub!tB+O2S2L!s[,1BQ2LO3S2MeS2NQ2M!sZ+WJS2Op,2mrO1!sV,!tl&Q!sA,3S2PeS2QQ2Pg00Y8S2RQ1wQ1xp,2B0O3S2S!wx$E!u,$S2T!s4'C!sM%O2S2UO2S2V!#9Y%2WQ2R!t8,!sH%X!s\%!}~/!sp-!sT3YO2S2Z!sv%!s|'[Q2R!#?J12\!sh'!#;/'!s7'?!s1,DO2S2]!ss1^!wW$ng00YiS2_O1g00ZUS2`Q!s3&[5S2aQ12f!zr$bg00[SS2cQ12!sE$\1S2dg00\US2e!s;']@S2fg00]_S2gQ2gg00^?S2hg00^_S2iQ!sQ&Q2fQ!sG$Q!sB$_CS2j!wz%_nS2k!ti$!u}$lg00`QS2mg00a8S2n!sA$8O2S2oO4g00a[S2pO7g00b;S2qQ2gO1Q!t79Q!t2$Q!t,&EO2S2rQ2mQ2oO4Q2pO7S2sO8g00b]!se,hO2S2tg00c?f0f2Q2Hg00d1S2ug00dQS2vO2S2wQ1BQ!s9$e1f0f2O2Q2vO3dg00e]!t=%f1O3O4S2xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__!#7`%6!sr$5Q1xf0!xM'!wf%y!xL+126f0!};/S16O2i277__arith!s~$7i287__sat17!s7$8i29!s7&8!s7$9i2:!s7&9!s7$:i2;:heq_!t$&B212;i2<5heq_B!s5$<i2=6heq_P0!s6$=Q!}|&!}N%QQ2PQ2SQ2WQ2XQ2[Q2\Q!zG'!z5$Q!z=&Q2bQ!z%&Q2d!x;9sQ!x]+sO8Q2tQ2x!vr%!vf%!v]%!vU1Ef0O2S2zQ!vN53idxp,3IDXO2!v@%!v5%!v&%!uw%!ui%!u`%!uV%O4!|r'zO2g00f<S2{!t<$!#@T+Q1G!t,%!#>T+O2!t`'G!s%$!#3L&|!xE%JO2i2>1z!u3$>p,4SPAN!sO$z!t#1!#?L+}O2S2~g00fX!#7#1!sL+3O6!tA&2|Q2~!t7&Q!t~%2}!t`,2|!t:%f0!tx%JO!#>h$>!yn-g00gA!#4z+1!t&/!sc$!#5>,!sj',2MRg00gbp,2rc!#Op+O3S30!#F|$iU!sB,O2S31!s=%kN!sY62!sB%mE!sB'm1O2S33!s=%o@!sY64!sB$119!s=-2S35g0133!s:16O2S37O2S38O2S39O2S3:!#@j$31Q3:Q14Q32Q39!s:&!s1$14Q33Q38!s:&!s1$14Q34Q37!s:&!s1$14Q35Q36!s:&5Q36f0Q!#RQ'H!s'$k!#HF%a!#J++!#8J'JO4S3;!wy$2Q14Q2yQ1Nf!s?$!w5$Bg014mg016Zg018G!#E~%3O2f2O2g01:5f1O1!#Ed%!#K6,!#Ee+f3O2!#JN'f2O1Q1o!#J&'!|Z$!t8$Nf2!yx$=O1S3<!#EB$!#9`-i2?1v!|u$?i2@1o!s1$@S3=O!u/$3;Q3=!u}&;Q3=g01;bS3>!uj7Q!#MH,f1!#3aK!s%/hQ2_g01=XS3?g01>DS3@Q12g01>mS3A!s1%?VS3BQ!s%-g01@5S3CO1O1S3DO1S3EO1S3FO1S3GO2S3HQ!sn'@TS3I!s1%A=S3J!tE$|!}^'3KQ!t4$Q3FO2S3LO3!s_%!s<'BQ!t4$2S3M!s9'CO2S3NO3S3OO3O3g01A^S3PO!#63'O3!#65&g01BJS3Q!s^$!s+$!#=X$4O2S3Rf2g01BhS3SQ12O1O4S3Tf1!sO05O2S3Uf3Q!sJ-VO4S3W!#75C!#<a?rQ2mg01CFS3X!s7$!#=^$R!v5+Y!s9'!|v$ZO3S3[!#=+&3\!#88+!tKW!t#%7!t:+]g01CiS3^g01DPS3_!sL$o!tc-!#Oq&O2S3`O3S3a!tZ&!tWa!#?_$?O2S3b!#?_03c!t$alQ2mQ3Y!su+d!suar!su$`!uk4!s[@o!xR%E3S3e!z?$_!s+-]Q2lO3S3fQ3[O3S3g!v+'dO2S3hO3S3i!t=&O8!s$'!#=j@i2A4__!#Q{%Ai2B4__!#Q{%Bi2C4__x4!s4$Ci2D4__x!s^%DQ!~r3!#=V$yf2f3O2S3jO2S3k!#JL$f2Q1Gf1!{~%lO3!sS$?f2O2S3m!#Bg%!sB$n!#5i%8O2S3oQ15f5Q1c!#=u$f6!#L]%yf7f8O!sc$p!up$!#6$0!s+8126!s+$A!s+$B!s+$C!s+$Df0Q1w!#@G&!#>1'1B!#7h+SfTfc!#D0$!#L9$:!#@hL!uG$!#6z'eO2e!#6oW!#6r%Q3?!#5?&LQ3OO3Q!#4p0S3q!#D&'!#4n-3Rf!#4J&6O2S3rO4f1Q!#4B$s!#4B`oQ3^!z]'Z!#3+,!#Um'3tO2S3uO3!|e+v!|e`!~S%3Z!su+w!~Sg]!su+x!tla!}e/u!}e$!s4'X!s+$]Q3YO3S3yQ3]O3S3zO3!#3,/S3{!#30H!s|&!#3'32o!#3'%|Q3yO3S3}Q!~x%~!t@$!t;$!wu'3`O3S40!#391!#37@!#3/$!#3#$!~w%!~o%i2E4__x!sF%EQ!{$6!~i$0Q1Gf3f5O2O3S41!~i&4O2S4!#NR&3O2S43!#IN'f8!~W&GQ1yf4f5O2S44!sY%5O2f7O2S4!#G^&!#34'4!#J&$47Q1yf5!{]$48O2S49!#6+$4:f5!s{$!#3T$S4;!#3M?!#3G=!s+$Ef0Q1wQ1J!~L+!#3Y5!#3N+fQ!#3KSG!#C>-O!#cD$eO9Q1ff1!um&2|!#[S$4<!uZ&=Q1E!#Cg[!#3s,!#Ay$EO2S4>!s:1DO2S4?Q3NO3S4@!#4?'!sf2H!#4[6O3S4A!#4]2!#B%+!#Ar%f3Q3UO4O4S4B!#AtdQ3y!|v'4C!#45e!#5F$2CO2S4D!t$+E!t$C!#3kh|Q!#3D'!#5d'4F!t$D!#UH'g01EVS4G!vj\~!#@i'!t|@~g01F:S4H!tv,!#@-L!#3u:Q!zq3!#?f&1f2O2S4IO2S4J!#3e%5O2S4KQ!#3[-3!~~&LQ45O!#;]$4M!#?e%4O2S4N!#N`'!#3[+5!s[&OQ1yf6!#4$$PO2S4Q!}#&RO2Q1NQ4R!#@0$!#?~b!#Ns+!#3T1Q1wfTfd!#3S%R!#?}Sp,4HDR0!#Q=%!#Qo7Q4=O2S4S!#uC,E!#Qt%S4TO4S4U!v@-E!uo%1EQ!#Qt$S4V!#QP$4UQ4V!#QP$!s1%!#QK-!#5#+Q!#x&-!#>z'4WO2S4XQ4Wf5!#^Bf!ze@eQ!#@^%hO3S4Y!{H$!s:'!#H5$!t]%ZO3S4!#Mm&!#^oHcf0!y7$!s0%4W!y2&!#^r%2P0O1!x&M!#7wN!v&2!#Q[-!wk$\f1!#Q[+!#6]B!#4d-!#4MD4[Q4Z!#?V-4YQ3]!#D5'!~VI!~;-xf!#k\&GQ1cf1!ve$!s'%!s8'1d!#Z7$!}/-!|o+!#fK/2P0!#fP%3!w>MO9!#\3-!zT$O4g01Fa!s8-f0!weI!w_3!wJ%!zhI!#6|$4Z!zAB!}Q&4WO2f0!u]M!u6Gg01HaS4]!#pU0g01IBS4^!#}w&?Q1EO3S4_O1!s9'!sU+GQ1yQ1?g01I[S4`!#qF14aO2Q1DO2O3!x8%g01J8S4b!sN1!#3x%!sY%cQ14Q2]!s:$D!s:$O2S4d!sf,_S4e!sf6?!#4k%4!s4'D!y}&D!s?$!yb'g01KFS4f!sh24_!uQ&4a!ud$!sS,lS4g!sS;1D!#sp+!sY,LRS4hg01LnS4i!v03jeQ4jQ4]!#u814kQ!w7,x!w7&lO1S4m!#wP2!w:&xQ4`!sk3nO2Q2Y!w5,S4oQ4b!sL3p!w6'!s4$q!w6$ZQ1NQ2Y!s:$O2S4r!sg'sQ4e!sg3t!sg$!tt$2S4u!w:'x!tJ$Q15!so$!w:-S4vQ4f!sl3wQ4l!w;'n!w;-S4xQ4g!sT3y!sT,2Y!#Gf+!sZ+zQ4hQ4i!s]3{eQ4{Q4]!#mk'4|Q!vq'Q!$0@%!vk&!sI,}O2Q2U!ve/~Q4b!sF+50Q!vT&V!vT$U!vT'51!sV&52Q4e!sV,3Q!vC0U!vC&U!vC154Q4f!s[,5!v=-}!v=/56Q4g!sN,7!v7-UQ1w!sN,8!v1%!sQ,9eQ59f4Q2Hg01N]S5:g01OCS5;!x}'O2Q4qeS5<O1Q51f;Q!s0$4rfBQ2HQ5:Q!sQ&!}L$Q4ceO1Q4dQ12!s%F!#h;%OdS5=!#fe3!s%>GO1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5EO1S5FO1S5GO2S5!#hR%Q!#hM&PPS5I!tW$!#cV$g01Q1S5J!sJ$!#hf$!#sF&Q18!s9'EO2S5KO4S5LO3S5!#hU&5FO2S5N!#h~15!sT$O!s:1CO2S5P!s:1@O2S5Q!to/Q!t%,>O2S5R!t%,HQ3MO3!s$/!#NP'g01QRS5S!s1%R;S5T!u+$!x\$U!#O4$5V!t60!#k9+BQ5GO1O2S5W!t;,!tZ%!vF/Q!vA&KQ18Q5KO4O3S5XQ5H!s[23KQ!v/5BO2S5Y!tO95AO2S5Z!tJ3X!sE'?O2S5[!t46!v:1L!v:1!v>%P!}F%\!#R`85DO2S5]!s:&!tn,L!s/&4>Q4?O3O3S5^!sv+!sq3!sf,ZQ5^O3S5_!sP&S5`!sS&!tO+!{X,!u<+H!uo5!v^/!sN+O!s:6P!s:6Q!sv6R!sN53HO3S5a!y2$!yj8Q!yG+5W!sw1M!u'/5N!s/'!{V'!{K+5Z!s^4!x5,5RQ4>!wy>b!vP'!s/+`!w@=YQ5_!wg35\!#WA-!t42!#e'7!#s#3<O2f8!#Gv+f4!s2-2!#W}16!sZ&:O2S5cO4!#eh$!sy49O2S5df5!sp-3!sp27!sQ&;O2O4O4!#I>D!s=9g01RdS5e!#UdUlQ3^Q2r!#IP&6S5f!#JHIZ!#gd,!#u%$l!#gj&;O2O3Q!#g_,O8!#X%C!s=9!t\L]!t\<2D!t\$4D!t\f!w$V3b!w$2!#sSI!vh%!yy$g!uR33b!#kt+2!#{t$5hO3!s;'VO2S5i!ueN!#_6a!#m_-5gQ3Z!tI+!w-Z!#MYB4H!#k;,5j!#^S,SHS5k!wkV!u2+`O3S5lQ2m!#wE&SO2S5m!#^lG!sX&WO2S5nQ2mQ5g!#^r,!z2[!uU+Q!uPW!uB0QO2S5o!uBH5m!u7U!sv@i!{m0!#dr`b!tj0!sr`4D!tfnu!srP!#t]nZ!#t]%!#tA2!~6ar!#ho/!zF`!#uI/}Q4ZO3S5p!#\U'!zTK!|e%p!zT-!s$=!#hkX!#uZ$i2F4__x7!s4$Fi2G4__x8!s4$Gi2H4__x9!s4$Hi2I5__x10!s5$Ii2J!s5$!$ED$Ji2K!s5$!$'&$KQ1!#MLE4lg01SlS5q!#O<&r!#w#%4!#Qr'f<O2S5sf6!#Qh+Q!sM+3Q1GQ5sf8!sC-4_Q!sv'!sL&:!#Zh'f<O!#?i$!sS'!#\l%4O2!tG-f;f7O2O3!#VH$f9O2!$bn&Gf=f:O2!$bt+Wf=!#RC+!sV&:!sV/>f;O!#4>$!s7$Sf>!sV/!tA$!#\p%5t!sH$?f?O2Q5tQ!s6&!uw$!#b0&Gf?Q1!#y]+=f>O2!tP%f@!sL&Ef@O2S5u!tQ+!#m/+>!sb&yf?f@!#RB$WO2S5v!#c#%!ts'WQ5vO!#m/F!s+Y!#zDC!s+$F!s+$G!s+$H!s+$I!s+$J!s+$Kf0Q4}Q4nQ4a!#]?-Q2YQ2UQ1J!$/U8f9f?fEfofpfrfsf{p+01@p,4SMODp,3B16!#nk%m!#nk$J!#bp$i2L2H!#b|$Li2M2H6!s2$Mi2N3H1!$Iy$N!w702I!vz&w!vz5wO2O2ei2O3H1!so%Oi2P3H15!s3$Pi2Q3H1!}y%Qi2R3H1!~4%R!t7%i2S3H1!#kR$Si2T3H1!tj%Ti2U2H!#db$Ui2V2H!#dt$Vi2W2H!#e-$W!u0'X2H!t>%Xi2Y2H!t=%Yi2Z2H!t<%Zi2[2H!uS%[i2\2H!tA%\!s+$Li2]1H!s1$]!s+$!#~\C!v<'!#hb$!v104X!v1$O6Q1\Q2`!$h$$5xQ5xQ14!$Ew$TIS5yg01ThS5zQ1`f0O2g01UHQ4WO1S5{O3S5|!#s+-4Xf0O4O2S5}i2^2bspB012^S5~O2Q1\Q5xQ5~!#rR$5xQ5}!t9%Q5yQ!t/%1O2S60Q5{O3!s}21O4S61!$cB%!sX-3O2!sU74O4!uK%Q5|Q!s^$i2_3Ybs!{0$_i2`3L!s3&`f5!sx/Q1oO2S6!s|7Q1oO4Q2{Q5yQ62!sX$yp-0f0g01UhS63Q5qi2a1nn0112a00020010000S64i2b1e!v,$bQ4hQ5{f1O6Q5qg01VD!uN$O2S65!xL'012_!s+$!u;%x!uD&!tw0hQ1`f2f0O3S66!u~8!sJ&3f1O3S67O4Q!~Z&_!uq&0!sx6!#wq%68!sy?2!sK&9!v0+!si/3!sD&:O!vE/Q5qQ64!v;112aS6;!v66Q!v&V6Q66O3S6<!u0?7Q67O3S6=!v+I5Q68O3S6>!sz?6Q69O3S6?!v+87Q6:O3!v%5;!v%4!u~j:Q6<O3!u#?;Q6=!#M^$!uxE9Q6>!stA:Q6?O3O4g01VcS6@Q1`Q2Af;Q!s1%1!$w,/Q1f!$#B2eQ!$#11!s4+jQ1_f=O2S6AO1Q!$uE3Q21Q6AO3Q!$pT&!v=$0!s-&1f7!tP-!tGV<O2S6B!s>58O2S6CO1Q1p!#[O%!ta2B!$t>-25Q6CO3Q2?!tr%!tt'f3Q1!#se$5!#gP&!$al%!#~I'S6Dg01W=S6E!$Ux&Q1cQ4<f1O2O3S6FQ1\g01Y1S6G!$u:$O2S6HQ6H!s?&QS6IQ6I!#7z'[;S6JQ6IO1g01[]S6KQ6HQ6Ig01\1S6Lg01\ES6Mg01]mQ11g01^KS6N!#g7$^dS6OO4S6Pg01_=Q11Q6Ng01_^S6QQ12Q6Og01`<O6S6RQ6IO4S6Sg01`ZS6TQ6MQ6PQ!s?+Uf1g01a3S6V!$\>$1O6g01b_S6WQ6I!#5g$XO3S6Y!vk'1Q10!u]%f1O3Q13O3S6Z!vb'v!sA,S6[!vG&4O2S6\O2Q1NQ6\Q1GQ6[!$r1%3tO1S6]O1S6^O2S6_!wf'i2c2gh!wl$cO2i2d1b!s3$dQ5qf0!v{%Q!vv+!tm%!tU+!tH+6O2S6`!tH&`Q!t,,!t#'!sl01BQ!w_&Q!wZ'Q6SQ6Uf2Q!v?-Q6X!yr,!v,-2!v,&!v&3!y<$a!t`&7O2S6b!t`&b!v&$aQ6^!tf'!th'!u\&!teB4!teG4!te:4O3S6c!te&9O2S6d!te&d!te$c!te0!tWA5!tW1!yR$!|,$!t^65!t^:5O3S6e!t^&:O2S6f!t^&f!t^$e!t^-!v=%!t^=7!t^63!t^:8!t^:8O3S6g!t^&=O2S6h!t^&h!t^$g!t^/!s}59!s}:9O3S6i!s}&>O2S6j!s}&j!s}$i!s}+!u[+!s}/;!s}:<O3S6k!s}&AO2S6l!s}&l!s}$k!s}+p,2MRQ30Q14!$e}%!t6$!$f0&g01cA!$h0/6m!t;$1g01e7S6n!w>'n!w>%11Q6nQ6L!s/$NQ6QQ6nO4S6oQ6T!s:3pf1g01fcS6q!we1n!#3q$r!uO&!$$Y$@f1!#w`$!#7m&1C!s;&!$+P%E!u~,EQ1I!sU-!#KW$!sR&H!sB'1S6sO2!%#P-Q!$tC%1hPg01j?!sZ'6sO3Q2vO3!xP'!#O,$i2e1rpB112ei2f3rid!s3$fS6t!vB%Q6n!s+'!vC7oQ6pf3Q!ut52!z[%!sZ<2!sZ61O2S6uO3!$,;&1f5f3O3O1!#NQ,@f5!ux+5!ux%vO2g01l9S6wf3O!$6v,@f3!sR+3!$`j$Q6w!s]$!#Rt7i2g2r!$;1$gi2h4rid!s4%hi2i2r1!s2$ii2j4rid!s4%jS6xQ14Q6Hg01mgS6y!uj'y!}{,yQ6L!#:G,yO4Q!#:X/yO4!y]$oQ!v01yf0!vd%\!vV$n!#4a,!vp5!|`,3O!wW2rO3S6z!yo-v!sP,S6{O2S6|!y{,6{!zK&!vV$0!w&%}!zt2!sK+!zp&!wx$g021<S6~g022gS70f0O1g024QS71O3S72O1Q15Q6wf0O!$CD%!s0$6{!zS'!zY'012e!za,k2a!zb%ki2l1a!s1$lS73!#5x&Y!v@0!u`%7!t~$!uN3xO2Q!uB%!u?/x!u?&!tN9!t=$c!s+$dS74O2S75O2S76O2S77Q5qf1Q6mQ77!t?$tQ76!#;2%!s1$14Q6xQ75!s:&!s1$14Q73Q74!s:%!s1$f0fRfNfJ!x\US!x\6!uw,!x_2SO3S78!#3Y-78!v47!s<'!v47!toST!toOTO3S79!to09!to89!to;!w/&!tlKV!tlOVO3S7:!tl0:!tl8:!tl5!t^JW!t^3u!#=z'6~Q70f1O1Q71!#8v/v!sb,S7;!tm0;!tm&s!tm0;!tm3!#?e/!tm?YO!#8;6!#?p-!tt%4!tt=ZO3S7<!tt0<!t^&HQ1If4!#7P%!t},<!t}4!t9/5!t9=[O3S7=!t90=!v/&v!t00=!t01!v,,!t0$7!t0=^O3S7>!t00>!uC/8!uC4>!t92!sz5_O3S7?!sz0?!sz/9!sz4?!sz/!u3&!sz1a!s@$!sw+!s>+bO3S7@!t+/<!t+4@!t+0!sj5cO3S7A!sj/=!sj4A!sj,!tn,!sj-eO3!sg/?!sg3!sO+f!sO+EO3g026<!$AC-!$Iy&!%<z%O!$Y`'wO2Q2W!#7w$!sE$!sv'iO3S7B!sR/7B!%<T0!sR,k!tJ&!#>z0!$K1%!$M;B5f!$Li;5r!$LaB!|l+12!$EM%3S7Cg026`Q1!#j9+O2S7D!td%S7EQ7DQ7C!s5'F!x&%7EQ7F!#9o%EQ7Ff1!#jU%O1Q1\!w4$!w=&!vv-yf0!uo%3S7GpB012>S7HO2!sX&7H!xB&2Q7Gg027@S7!$<K$yf1!s_$S7J!s~+!su$!%Nd&!$En%1yf2!%Nw'7KO2O3i2m!#l_&B012mQ1nQ6!t+$^S7L!vr%!s-&O2S7M!wA%!s-$1hQ!$wm$h!u=$!%5#$n!sQ%!$5v%12O1g028Hg0297S7Nf0f1g029fS7O!u?$OQ12g02:PS7P!u+$8O2S7Qg02;:!s6$!ty$RO3Q!sF&!%#S'7SO3S7T!si%Q7R!s/'QQ7SO3O3S7UQ4hQ!%>?+2;!$E3$E!#ZQ&Q!#u>%cg02<US7Vg02=2S7Wg02=OS7Xf1O:Q2`Q6GQ6G!tw%>0O!s,$X!v1&!uV$?@!tH$Wg02?fS7Y!t5:Q7VQ7WQ7XQ7Nf0Q7TO<Q!sSLUO<O4i2n3lm!%?t$n!%@V$O7i2o7fv_lis!%?~$oi2p8hyp!s8,p!y%+Q7J!y&5!$nU%O2O2S7ZO3!%2%,0O6!sb'zQ7ZO3Q7KQ12Q4kQ4oQ4pQ4sQ4tQ4vQ4wQ4xQ4yQ4zQ4!$5v$!uQ$4]!~8,z!#3\&!$ML+!sA'{O3S7[!ut'xQ4`Q7[!~e&Q1C!s3,!#zW+b!s;'!$MX%!#3P4|O3S7\!yZ&]O2Q1NQ7]!#3c/Q4eQ!sI&!$Mo/!sm/}O3S7^!sm&_!#4p$7_Q!$N/-Q4fQ!sI&!$N%,`!sj,~O3S7`!#6R+!s]'gQ!s<'!s]+!tI-p+01@O3S7a!sJ%7a!s`,`Q!s<'!sZ5A!#7e'2Q4|Q4~Q50Q52Q53Q54Q55Q56Q57Q58Q4}!wq$UQ12f5!$N`$14Q2zQ1N!#4<&2f=!s?+3oQ1N!$v{%O2fE!s?+5uQ1Nf@!wx'2QQ2Pp-0Q1!$$c@!$FO0!$L513KQ!$I&35L!$E`-5a!sC'LQ4@!$Bz,!$Cf+S!s+$T!sK$<O2Q3!$G>3!%8V';!#3^$bQ!$Jg,!sf&U!$G:5!s^$7b!$L9&!$Eo/!s\+R!s:5!%9Q,!s:+4?O3!s~&7b!$Nb3!$FQ'!%9N4!$EN;7O2f:Q5d!$E=$U!$Dy98O2f4Q5c!$Dq$r!$DX\!$B/K!$5n$!$Ce8RQ3tO!#a6$3Y!$Cj~!$Cj1u!ta<6]!t\$5g!t\O!t:@!$D~$!t4$5iQ2l!$@aL!$4n?g!$8pO!$x-V3u!$od+!$8q-4D!$8q%!%-J&2o!zp%`O3S7c!$6}G7cQ4H!s|'u!$?<%6^O2!w=,!uJx!$@M%!%Nj'7d!$;'1!v/@`!$k9/!$=zbY!x08g02@SS7!$J>7f<O6!$:8l!s+$F!s+$!#ES$H!s+$Ii2q4__p!$9n$q!#7zD!$8|'6!#=d'f:O2S7f!#Qw$!#:^%!sM17f!$9K/!s@%3Q1yf!#W$$O3!s:&9!#^J'15f8!$6k+!#WO&yf5f4O2!%1y%7g!#>3%g!%2R$!#jA'!#>m%!#wa%8O2!su%!#wa$!t9&8!t9$fA!#KL-!s+D!$6l`qf0Q5qf6f=fMf<Q1w!#=l/NO3p+01Sf5!$6d,3idxf;fBfLfVp+01Ap+01R!$6\$OB!#L^,!$2~$L!s+$X!s+$T!s+$ii2r2q!$4#$r!s+$!$5O%!s+$S!sP-Ui2s2r!#MZ$si2t2q!$4Q$!#E;$V!s+$!$5G%!t4-Y!s+$ei2u2q!sb%u!s+$Z!s+$[!s+$!$5;%!s+$]i2v1w!s1$vi2w1E!s1$wi2x2Hq!zC$xi2y1!s1%yf1f0O2i2z1xn!$1%&0012112z000i2{2d!tD%{i2|2_!{;%|i2}1!{^%}!sh%!sc1!s/%i2~1i!sb$~i303AL'pB0130i313_H2!s3$1!se=!t,$]i323_H!|L$32!sSE33_H!s3$33!sSC!u@%!sL+1!sy;42r!u/%4!sR7!vF%!u\$bi352W!~[$35!uT111!tR=!uM,!sL@3!sLG!uFD|i363WF!uG%6!vA?!ya$372Hc!sR$7i382Hf!s2$8!vSE93Hb!t3%9!sSC!s+$c!vz?!sy%:2!sx&:!sRCQ4^Q6FO1S7hei3;2Hd!s^$;i3<1!s1%<Q12Q6DQ7h!#4$+3<f1!$1Z7<!s-&8!s-&4!%[u$3!%[y/Q4XO2S7i!#\h+4Xg02A7S7j!$2r/=!$2z'!s-%5!st,2O1O2g02AW!%v8&!%1%$7k!s6$<O1S7lO2S7mO2Q5yg02B4S7nf0!t/0>!$3a'!s-%6!t//2Q!#dm$1`O1S7og02BLS7p!uk'g02CoS7q!u6%Q7j!#x&$O1O3S7rg02EQS7s!t:,?!s-&;!s-&7!t:+f1O3!#:-&pB11!%el$!$3PU>O2S7tO1S7u!sA3:O2S7vO1S7w!sA36O2S7xO1!ur,!$3p27t!#]E/5Q7v!s708Q7xO3Q2>O!#rP'f0Q!xO1Q!xJ2@!s-&!yH-!xJ0Q!x$&Q!w{4A!s-&!y4-!s`+S7y!w~%7oQ7rQ!wF/B!s-&!xb-!s]&S7z!wI<!u4-7y!tf;7z!yE'!tE5C!s-&!xm-!tE+{!tE5!xfXBO2S7|!s>+!xl+7w!xB>|!xB3t!xB3v!xB5!x<57{!wvCE!w~5!|s2!vT5F!w{5!|;<g02EoS7}!#Z4&!&/r-cQ4<!$Nn$7~O2S80!xE/80!zS3E!$E$$81O2S82O1S83!uP&S84!uS8F!sX&5O2S86O2S87!uH'!#30'Q!#3'$!t=$!#3',88!ui0G!sp&9!uX5S8:O2!%LwT!%Yi4!s/$4>Q!%gk$!%Yt28;!%L=6!#Tl$3O2S8<O4S8=!%<VC!%f$C!%coD!%cBh!%Xd'8>!#TMH!s^&_!s2$o!#Q8&gQ4Z!}g$8?!#TH'!#LsX!wf03k!zF$?f!z+$@!s3$xf4O2S8AQ4N!{5+f4!{-$Q!#JQ%O2!#J2R!%zw+!#ln'w!%aU+{p+01L!%aV-!#nm$!%<\H7}Q84Q8:!z\Ag02FJQ7kQ7lO2S8B!$5U%7kO2S8C!#q]&!$7u%1E!}$$!uJ%S8!#oe&8E!sN'!s\$FQ63g02G2!s}%f1O3pB0000i3=2HapB013=S8GQ!sP$!sa'm!$+2-3=S8H!|G%f2!%2G/7kO2O2Q8CeO1S8IQ8D!#QC9!%V#4!|z2?!|z$S8J!}#8K!%V>=!s+%r!$|j2!s2'O4S8L!}AC!#WO9!#U:98O6!#[AAi!$q?+2GO2!#W5'S8M!#W8`aQ2mQ5!%lk&S8N!#3I~!#3IG!#[h%f!s/'[!#a^$!%ct18O!#a-I!sk$8?Q7d!si$g02GVQ!#[]'!{9%PQ1^!#F9$8QO3S8R!#3t1!#Yke!#YK:4f6!%nm$!&=5$S8SQ15Q3lf6O2S8TQ3mQ!%oD%GQ4O!s+$Pf6O2O2f8O2S8U!sB&!%Vc$cQ3p!#X/'!%9T'!}30!#4oO!s+$!#W{-qf0Q2F!&A4-J!#59=!#WR'Gp+01O!$g/%|O<!#5>,:!#5D4i3>!&4h$20pB213>i3?!s7&1!s7$?!#5f55yQ87!#>h7H!#=v%VO2S8W!#A/'!#>D1I!sL&X!#>D$i3@2HipB113@f1Q7nQ3C!s|&89O2S8YO2f3Q3C!#6~4g02H9S8Z!s[&3!%X1+4WO2S8[g02HdS8\Q5y!zB$nQ7jQ1Ng02IIS8]Q3CQ1E!&A=$Q1EO2S8^Q3EQ4W!s:&!sm%_O<g02IkS8`!tm0!uE%K!#C>$2S8a!#8'+jQ8aO1S8bO2S8cQ!tP4Q!tK+8^Q8aQ8b!t@&8bO2O<f3O4Q8cg02JRS8d!t>0L!t>+e!$?A$!t>&eO1S8fO2!%R&u4H!%R&E8[!$+?<i3A4cstr!yj$Ai3B3Hi!z0%BO4!yy6!w+5H!s-&D!s-&@!y[&g!#@D$hO2O!$=>$!#Eo8!#IE$!&,I$O1O3!zO&8hQ3C!#5I$!#=r3!x[+8e!xF+8fO2S8i!x>CeQ8f!x>'f!x>$4O4Q8iQ!x92M!u;&jO2S8k!x<0kO1!x99!#=4@!#x8&4>O3!#wC%!#<~1l!xt,W!%yNe!%tI'S8m!#:MC!%xVC!%]VP5pQ2rO3!#su,!%&D&!&&w5`!%vr$8n!%vr$8o!#Fp%!si$!#9|/!%idiBQ!%vJ+4O2O3S8pQ42Q4!#kC%Q1!$z|&4L!$}[$!#3t$qQ!%X<$!&&0&!#kZ&7!$%i$8r!sS$S8s!#9u'E!#lZ+!#9aLf0!#96/!$ye4p+01C!#iu&S16!#GZ@3A!~,%!~'6!ud+4X!#6c%t!#P:%!s4%uO3S8veQ8v!&BA%8t!v_&!~$3f0!{&%wQ6WQ1`fK!uo%012>f1Q8uf0O!$z2$]!#QW?!~f6X!~f&ei3C3YB!#4J$!xH$3@!#;1$Q3Bf0O1!#:8&XO2S8x!#Qi7!#3?%Bf4O1!&:G+Q1NQ1GQ7j!s=$!%QG,!#v,'8y!#3^9!sp%!vb$f0!sW,!uo$zS8z!s{&O1g02K7!$p'$!zD&3BQ7jQ7jQ8zg02K\f4!tP'!#4M$!s`&2O<!tx'!$5Q'!#;\%!tm,{!#:6$S8|Q8yQ8d!$W;$!#4`%!$V_$S8}!#4b4!#Bn&!%i`7!%GO0!%yP21Q2b!%HG&!#J4&!%yYe5hO!#~de!#43%h!#Fo$4HQ7d!s}3!#KL93!#y`$!#3oEqS8~!v^&2z!yY%f!yT8f3!~Y:qS90!$IN$!{v>Bf:O1O1S9!{}1!#:D$SQ1oO3!sK'3O3Q7jf:O1f4f5!#=T%!~sT!|h%!uY$~f0O1!$wg%102011112af0O1!sK/O4O!#af/80Q81O4Q!#^R=7kO2S92O2S9!$I:/93!#^R2B!#<v$94O2S95!#I@'S96!#Fe7C!sU&7O2S98O2S99!v~;!t:$!#^O,9:!vy0D!sp&;!#^O59<!#^OU!#]v,!#]\~!#]\N!#]/b8PO3O3S9=!#]/q8@Q!#\s9!#Xi$!#\sr|p+01M!#\s]96Q9<!y$B8BQ8EQ8GQ!#[<&Q!#Zy=!#Z:,!#Y^D!#XMD!#Wx~!#Wx+!#W5P9=!#W5&Q!#Vj~!#Vj18SQ!#VO'!#V66!#_b%!#V6~!#V6MBp+01Hp+01P!#V6%}!#V6BpB213>p!#Ux=99!#69'8!#oi+!#5U'85!#5H'!#UM49;O2O2f4!#?y'!#BB5!#UJ$!sF&!#UO'!#@I%4WO2S9>!#B,:!#@v08{!#UI%8_O<!#O\,W!#T|/WO1S9?O2S9@!#OdBWQ9?!#At%9?!#T|'9@Q8dQ8x!#OL/xO1S9A!#Tbt7d!#TbH9>!$Y{@!#=W&!#TS;!vj&!#;d-IQ!#so'!s-$A!#;&%B!#7m$C!#TXH!#G]%1S9D!#?y/9C!sB+!#TeBx!x/+9AO2S9E!x#CxQ9A!x#'A!#Te'9E!#Te2J!uH&FO2S9G!x?/9GO1S9H!#ThF!#T7O!#Sb~!#Sb;7d!#Sb=8o!#=/%!#SFz!#S348q!#Fw-!#R}+8s!#6O'!#Rh|Dp+01S!#Rhn!#Mo'9I!#DX%1EO2S9JO3S9KeQ9K!#Rm%9!$b5$!#dy$!#RY&H!#RY/9J!#RYD!#Fu$!#RY45!#RY+D3YB!#fv$Dp!#RY586!#RN8!#Ov-!#Og6Q8~Q!#KK>93Q!#K?7P!#K?~!#K?Z93Q94!#K?@!xI-LO2S9M!#KD/M!#KD2?!#3U%N!$,<,S9O!#KA18gO2O2S9P!vd<M!#K11Q!#61&B!#J|6R!#J|~!#J|~!#J|p7d!#:5$S!#J|~!#J|/!y4+!#K%t}p+01N!#K%^OQ9R!#K%~!#K%~!#K%~!#K%>S!#K%~!#K%Z!y|-!#K-~!#K-NCp+01Ip+01Q!#K-%~!#K-eP!#5~'95!#K-+!#5R'7!#K->BO2O2f5Q3D!#K%<D!#J|'7k!#Jw%T!#Dw9DQ7k!#e-&kO2!#Ju82!#El'83O2S9U!#ElB2Q83!#sS&3!#Jm+UQ8dQ86!#Jm/6O1S9V!#Jmt8P!#JmIT!#JmaD!#H62!s-$FQ94!#7L$W!#J[HD!#@r19WQ3D!#JNC6!#JN+VO2S9X!w`C6Q9V!#JN&V!#JN+X!w`$Y!w`0YO1S9Y!#J6~!#J6~!#J608P!#J6@!#<A$!#J6~!#J63!|}$!#J10!#5W/!#J6|Ep+01T!#J6m!#i+$Z!#CX%!#J1$[O3S9\eQ9\!#J1&Z!sW$!#J10E!#J10[!#J1EM!#J1797!#J1+E3YB2!u/$Ep!#J1598!#J1yM!#J128j!#J#~!#J#VMQ9N!#J#%!$QDRHO2S9]O1S9^!sA3DO2S9_O1S9`!sA3@O2S9aO1S9b!$1z$!$Qk%S9c!$Qn/9]O3S9d!$Qq/9_O3S9e!$Qt/9aO3S9fQ2>O2S9gO2S9hO2S9iO2fZQ7}Q9cQ9iQ7IQ!$0O$`!uYEf0!u'3EO2!uv5A!s;%oO3S9j!u='!w,$d!t=&D!t=I!#\[&0Q!sn:@!snQE!u=,!w#-!sx&2`g02L@S9kO1Q1]Q8QO1Q7o!#3R$S9lQ12Q!%w_+gf4f3f2g02M?S9mQ1`f1f0!$Vc'gf5!sG%O!s3'Q1Gf!#tI+f2!#Ou$f1O4O2S9n!t5%!t%/f1O!s3'Q1Gf2Q7jQ60!s[$0O4O2!t3+Q!tM%2!'M1$!t~'oQ9nQ1gf6!tK$!sI%3f2!sI,g02M\!t9'f0O5f0!$f[/!s-%0i3F3bs!$kG$Fi3G3bs!|G%!$tg$li3H1m!s7$Hi3I4segs!s4$IS9pQ2`Q!vm$!v\/9opB113F!s+$!$qM$l!s2$H!s+$IS9qf0!x@/4T!u5%Q8X!s/'1Q!#bO&r!}X$!xp04TO!&oz3e!#TE+4T!#T8%9rO4S9sg02OHS9t!sV+4S!sl%fW!$VpT!#=xQ!#=%@`!#<v+2o!&kB-S9u!#M@p!#>XD2oQ3i!#>X%e!s=,8nQ3[O3!&q&$9v!$6${!|M$0!%qE%9w!#T/%!#<H&f3Q4:O2!$5d%8rQ48O!';[%9x!#>YVp,1B!$GvFP!#>YF!#>M7!y{$O3eO7Q9pQ!{Y1!zn$9DO2S9yQ9F!{['5Q94O3S9z!{Y2!sK$!{Y49yQ9HO2Q9zO4S9{Q!{G-80!sZ%f4!{G~!{G%!zg~!zg48?!|>,9vQ7dO3S9|!zQv!z>71cQ49!$<b'GQ9!'WM,S9}!zCzB!#Sv,!zCV!xw$!zC<9y!zC&~Q89Q97!z53~Q89!z55~Q9YO2Q97O4S:0!z5/93!sZ%!z5~!z5~!z5<9=!z5-|!z5%:1!z5~!z55!#p/&GQ9}!z5-:2!z5z!$D#0S:3!z8T!xz$!z8&!y8-M!yY'DO2S:4Q97f3!yC~!yC~!yC;S!yC,:1!#SS$!y@~!y@4!#S>/GQ:!#au,!yBUQ!xgWMQ:4!xg%:0eO4!#Q{'9{!s40s!s40bg02Q@S:5f@O1O6Q9`Q:5fD!s2%^Q:5fH!s2$7}Q9dQ9hg02S5S:6p,!'bj&p,1oQ20p,1rfH!+4}&UA!'a\+!y}W!'@M,!'@'D!&_FD!'>vf!'>>NQ!'>9]!#[d,2o!s/'lQ3yO3O3S:7!%C5&}O2S:8O3S:9!#b>'!t,?:9Q!'>f~2Q4JQ!'>H$4MQ!'=z/!#k#&GQ1xQ4!&nT$::!u8&;!#at$:;!'=n~!'=n%~p!$e{-!'=q%S:<!|zO!%j`2Q20O3S:=!u=&=!'iX%!'W3R!$Nc74\f1Q8<O4S:>!#h@H5pQ3^Q!y$-!xGK!tY-!s2%!$XM&!%XM$Q4IO2S:?!&M\%!s@'!x@%I!x@%@!x@$!#mJ$!wk1!#v|6O3S:A!w?O!te$7~Q1~O3!#`]%7~!vD$^Q!&>\+f0O3!#\n$2>S:Bf=Q4!#P{I!#lWA!~0W!%M_$!#ln'S:C!sVA4Z!%Mb3!#mH91!%I0-!#pm$:DQ15Q4W!#GQ%!':7NO2Q1~!#c},!vp/0!{M-Q:=O3O1e!#La1!$'P/~O2Q8Vf!%,&U!wG2!$%`-!#KcJ!#6/'!s+&]!#6>,[!#6>$EQ:8!#]4$!|0R!#5Q$!u%1!#>C&0!|>,!%nB$Q3jO2S:F!#K~+!|=&!sG$!|E$3j!|E%G!|E%!|G8!#54$!$$K?O4S:H!xYN7!#Z_2!x$':=!x$$O4eO!$$b$eQ9gQ!#>$44p,1rfD!#>$~!#>$~!#>$~!#>$V!#=g'2!x|$IO3S:J!#=gHJ!#=g~!#=g@::!t~&K!#;>%K!#=UdQ!#<wb4O3S:L!t_&L!#<wh!#<gJ!&q1'!#x4&!x3-!#<r]:?!#wJ':@!w9&M!#306Q!#<;U92Q23!#<;'92Q:Bf=Q7k!#;v~!#;vE8P!{eH8P!#;sX!vn%5!$,m&!#;pS23!#;pB4O3Q:L!#;p393!#6n/23O2Q9;!++VV!#;pY!#YF-!#;p':EQ!#3{$N!#;Zv:F!#Y9+!#;H$:G!{,&O!#;9>Q!#:riL!w&$!#:r+fQ2>!#:r57p,1rf@!#:r~!#:r~!#:r~!#:rWJ!#`;%!~$I:P!#:g~!#:gAK!#`e-Q!#93%Q!#:l~!#:lI7O3S:!'il%:R!#:l~!#:l=!$W2&!x8-!#:l`!$VH/:M!#^c1!#:sfLQ26!#:s+L!#:s$!#8K&!#:x~!#:xD!$zG+:C!#:NK!vP,:D!#:KT6!#:KB7O3Q:R!#:K4M!#:K06O2Q8g!'eZJ2!zA=!#:KKS!#:K6N!$;+%!#:Hw!#fA0!#:M%O!s=/!#:O~!#:O$R!w-$!#:O'29Q2=fxQ7}Q1AQ2<p+01H!s?$:Q2;!#::V12Q!+49-!+3jC!+2rD!$@yP!sH:!+0iP}!+0?'!+01i!s+$!+0%641!$A,%!+/-'49f5O2Q!+-T~!+-T&p+01@!#c:/!+-ZO2:e!yO$MQ1T!sq$f{!yHX!%VH94>Q!%V:7!#A2M!#?8F!&/w$Z!+7C$:!$[v&!#Ajd!tJA!+9r$Z!t<J!zrG!%T]&:S!'NA$!z}$!+GH'!t0C!$_VM4H!s},!#B$r!#@3%yf3!'x\$Q4K!%T+,7Q1G!+'F$!++#%O2!+Sk$5Q1E!+7{$N!s0&!#B9^!#lV,!|=-3idx!|a%!#lV8!|GN1Oe!%]^$!s$1i3J2Y!$kn$Ji3K2Y!$Ho$Ki3L2Y!vs$3Li3M2Y!va$3M!s+$!%~/21!%~/G1!%}Z4N2NG!t2$N!t\%!s^$!'/50!'-94!%zE5h!$AH+!%oP%!'-V<!%y{5h!$@`+!$C+%!'1g5!%yG5h!$@u+!tE+!'2+/!s1D63!'8e3!'2^3!s7E!vO$!'3$Ei3O1l!x0$Oi3P2b!&,e$P!wn&10113O!$K|$2112d13O!sS%!sd$0!sMI1!sMI2!sM>!sA%!u//!&+<1!z-9^!sL7!&/'0Q3WR!{;%Q!sY$|i3R2Y!z5$3R!{;+0!zm8li3S3WRs!se$Si3T2H!{z%Ti3U3HWr!s3$U!{[Bsi3V2SH!sR$Vi3W3_H3!s3$W!uZG!&3[3!sL92!sLH3!vtH|!sL?!}|%X4SPAN!v6$X!s+%i3Y2SK!s2$Yi3Z2CB!s2$Zi3[5ATOPR!s5$[i3\3RI!$Id$\i3]3RI!$Id$]!wR+!#3g9i3^2R!%M&$^!w8?!sR%_3RAL!sS$_!sSE`2R!y#%`!x9B]o").
Qed.
End SLOT.

(* [comment removed for export] *)
Definition rmalloc_fp (st st' : mstate) (lo sp : Z) (a : Z) : Prop :=
  ralloc_fp (fun k => k <> RKGroup) st' lo sp a \/ new_reg_addr st st' a \/ free_slot_addr st a \/ grp_hdr_addr st a
  \/ fresh_addr st a.

Lemma rmalloc_fp_mono st sta stb lo sp a :
  (forall rid r, (s_regions sta) !! rid = Some r ->
     exists r', (s_regions stb) !! rid = Some r' /\ r_kind r' = r_kind r /\ r_base r' = r_base r /\ r_len r <= r_len r') ->
  rmalloc_fp st sta lo sp a -> rmalloc_fp st stb lo sp a.
Proof.
  intros HR [H|[H|H]]; [| right; left | right; right; exact H].
  - destruct H as [H|[H|[H|(rid & r & Hr & Hk & Ha)]]]; [left; left; exact H| left; right; left; exact H| left; right; right; left; exact H|].
    destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    left. right. right. right. exists rid, r'. split; [exact Hr'|]. split; [congruence|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
  - destruct H as (rid & r & Hr & Hn & Ha). destruct (HR rid r Hr) as (r' & Hr' & K' & B' & L').
    exists rid, r'. split; [exact Hr'|]. split; [exact Hn|].
    assert (LRE : lr_lo r' = lr_lo r) by (unfold lr_lo; rewrite K', B'; reflexivity).
    pose proof (round_up_pg_mono (r_len r) (r_len r') L'). lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section FASTFACTS.
Variables (st : mstate) (LB : list block) (sc n : Z) (g : aptr) (k : Z) (t : N).
Let st1 := set_tick t st.
Let mr := get_meta_rec st g.
Let st2 := upd_meta g (m_set_avail (m_avail mr - 2 ^ k)) st1.
Hypothesis MF : RMFACTS st LB.
Hypothesis ACT : active st sc = Some g.
Hypothesis AV : 0 < m_avail mr.
Hypothesis K0 : 0 <= k.
Hypothesis LBK : lowbit (m_avail mr) = 2 ^ k.
Hypothesis N0 : 0 <= n.
Hypothesis NFIT : n + 4 <= 16 * size_class sc.

Lemma rget_meta_rec_st2 : get_meta_rec st2 g = m_set_avail (m_avail mr - 2 ^ k) mr.
Proof. unfold st2. rewrite get_meta_rec_upd_same. reflexivity. Qed.

Lemma rfast_slot_ok : exists b r,
  slot_ok st2 g b r k n
  /\ (forall a, r_base r + snd b + 16 + get_stride mr * k - 4 <= a < r_base r + snd b + 16 + get_stride mr * k + get_stride mr - 4 ->
        free_slot_addr st a)
  /\ k < 32 /\ m_mem mr = Some b /\ (s_regions st) !! (fst b) = Some r.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMalloc_fp ()) [] "#+c`p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g02U5p,2rcg01j?S10p,2stp,2LBp,2MFO5g02Vkg02XcS11!sD$O1O1f!sO$cp,1gp,3ACTO3g003LS12Q12g003gS13g008OS14!sR$O2S15g00>KS16!s8$g004CS17g004aS18Q!s%'g00?AS19g005FS1:O1O1S1;O1S1<O1!s4%=O2O2S1>!t=%7US1?g002nS1@g02ZLS1Ag02\;S1B!uJ&1gO2S1CO!u<$cO3S1Dg01IBS1EQ1?g02]kS1Fg02_SS1GQ1CO1S1Hg00b;S1Ig01\ES1JO1O3O1S1KO2S1LO2Q12Q1>Q1Lg00?fS1MQ1J!s%$Mg01e7S1NQ1N!ts$2a<S1Op,3st2p,1gf!vd$1kp,1nO6S1P!sq$@!s+$3g00DSS1Qg008mS1RQ!s%$g005kS1Sf1O1g00O_S1Tg002PS1UQ1@f2O3O2Q17Q!vk-Q!v^'VO1S1WO1S1XO1S1YO2g00P<S1Zg00WJS1[p,2mrO1p,1kO2S1\O2S1]!su$!sb$^O2f0O2Q16f0Q1Q!ta$]Q!s]+O2Q1^O2O2O2g02bn!w=$f1O2S1_pB1000i201apB1120S1`!u_$6p,1k!u$'!tf$aO1S1bO2S1c!sH$?Q1FQ1G!t3&g01b_S1dQ1J!t%%eO3!x+$1[;S1fQ1N!sJ$[]S1gQ1UQ1Ng01\1S1hQ1Ug01^KS1ig01_^S1jQ1NO4S1kg01`ZS1l!sW$iQ!s?+mg0023S1n!s?$@f1O3g01fcS1o!{p'6Q1dQ1Nf0O2S1pO3S1q!uy%O2i211rpB0121O2i221b!s3$!zu$rf0!yL%!uY$DQ1KQ!s:%!s1%!ud'Q1Fg00UHS1sQ1F!wC%!v-1f0O3S1tQ1f!z3$tQ!{3$Q1Ff1Q1IQ!zn'Q!zV-Q!zQ'Q!z1&!wP%!w4,f4Q!vu%!uA+!u<'!u7'i235MEMnn!x;$3i244Hmem!s4$4f1!t6$!tv1!vE$Jf0O2O3!tr+Q1e!ts/g02dep,2rcQ!#478fZQ!#4211gf3f!sy$Cg02hQS1u!|z%j;S1v!~W0w!uV$2Q13Q14g02kmS1xf0!zv%6Q!s2%g02AWS1y!zP'!|I&zQ!zP%{!#3{$|!sq2mXS1}!sq-!s2$Q!sT'~!sT2oCS20!sT'3Q!s2%!t?$9!s%-!tH%2!s'$2O1S23O1S24O2!#3y%?Q1@g0311S25!sg+:O1O3!#5h$>gS26!tH/Q1A!tq-!s2$Q1=O2S27O2S28!tq-32_S29!sT%S2:Q16Q!s5%Q1yQ1z!tz-VO1S2;O1S2<O1S2!su$>!yJ%!tt+!t;+!s\$23!uO%?!tw$!sH&!uz'4O3!tl$4!t>&!sp%S2@!su%2:!sY$M!s{$@!se'fg01YQS2AO1Q1gQ1JQ2AQ1hQ1Jg01]m!~3'@g01^dS2BO4S2Cg01_=!~N-@Q2Bg01`<O6S2DQ2AO4S2EQ1l!sv$CQ!s:+Ff5g01a3S2G!~b02Ag034KS2H!{Q%!z5&2I!{Z$2S2JO3S2K!wX/f0O2S2LQ13f0Q20f1!ug%!t[$LQ1?g00d1S2Mg0365S2NQ1xf3O1f1O2g00dQS2OO3S2PQ13f2f3O2S2Q!#6g$!#6m&51i!}J$5!#4>$62ai!}y$6!we&!~j/?Q!#6=%Q!#68&Q1kQ1mQ!#5U'5O3Q!#5P/pO3S2R!sd%g021<S2Sg022gS2T!|\&4QS2UO3S2V!zG-T!sw,S2WO2S2X!{:-07oS2YQ2WQ1YO2!y'$S2ZQ13g036VS2[f1Q1R!vO&!{]+2S2\!v6$9JS2]g00;9S2^!y[$1S2_!#4x&!#4z+!t^%g038LS2`Q1[!|+'!zS+Y!s;&Q2`!tV&!zC$7!za$[!tL%!{v$24O2S2aO2!w>%!sL'!x5$!we$Q1ZQ2`g03:4S2bQ1Af4O!x\$Q1[!s1$2!w~/!wy%!sr&!t=&Z!t@'2\O2!}=-!#=x$9!#4[,2cO1S2dO1S2eO1S2fO2S2g!t0'!u~,!s$3i272mrpB2127!u{$!#6//Q1x!#=}'S2h!#60$!#8&'!#5@$2i!sX1}!#>W,6!s5,!sU+j!sU020!t/-k!#5p$!sX'!w#%lO2S2m!wg-5!sx+!#5R&S2n!wD$!#5P2!tX1!s5'!#5V%oO2S2p!tX-9!tX-q!#5T$!tX+>!u2%rO2S2s!tZ,!sz,2?O3S2t!tu-!u=+!#56/!t2+O2S2uO2S2vO2S2!w<$2q!se$!#5?,!#3@'!#36+!sg-!#39'Q2MQ2N!wa,f1O2Q!#3,$xQ!~|1!~w'S2y!{{&!~t6!~<%!}s%!}[%!}@$Q2!#C{$!}>%!wL32S2zO2S2{Q2_O2S2|O!}18Q!}+$!w1-}!vR-Y!sA,!}5,S2~!tQ$o!}8%!sF+aO2S3!uM&S31!sJ'!}6%x!}6+Q!}1$!t?'1S3!vX$!tP,!}:;S33!tB'Z!tE/zO2S34Q2gO2S3!sR+6O2S37O2S38O2S39O2S3:!|{3!#BnO!#Ar%7O2!#BvBf0!}m&!}A%!|p%!|A%!|#&!yu:!#8L$!#<102EQ2Ff8Q!#;/-2JO3Q!yG?!#9=E8!#9=5Q!y|+!#8q18O3S3;!#7=13;!#8i+Q!yu6!w67!v2o9!v2t9!v2O9O3S3<!v23<!v2Q!z@W;!z@H!w-m<!w-t<!w-O<O3S3=!w-3=!w-S!v&i=!v&t=!v&O=O3S3>!v&3>!v&O!z0W?!z0I!v~f@!v~t@!v~O@O3S3?!v~3?!v~Q!uzcA!uztA!uzOAO3S3@!uz3@!uzM!yxWC!yxI!vv`D!vvtD!vvODO3S3A!vv3A!vvO!ur]E!urtE!urOEO3S3B!ur3B!urK!yhWG!yhI!vnZH!vntH!vnOHO3S3C!vn3C!vnM!ujWI!ujtI!ujOIO3S3D!uj3D!ujI!yXWK!yXI!vfTL!vftL!vfOLO3S3E!vf3E!vfK!ubQM!ubtM!ubOMO3S3F!ub3F!ubG!yHWO!yHI!v^NP!v^tP!v^OPO3S3G!v^3G!v^I!uZKQ!uZtQ!uZOQO3S3H!uZ3H!uZE!y8WS!y8H!vVIS!vVC!slHT!sl?!wBVU!wBOUO3S3I!wB3I!wByW!wBE!#\+$f0!vTDV!vT9!s[AW!s[01d!s@$HQ2If!#pq$!vF$!vC'f1O2S3JQ13f1!#bE72x!#n0$4O!#^q5!|EXY!x%OYO3S3K!x%3K!x%y[!x%O!wF<Y!wF<3!wF64O2S3LQ13f4!wF@7!wF>!sr'5O2S3MQ13f5!sr@8!sr7!x8V]!x8O]O3S3N!x83N!x8y_!x8O!v]'7O2S3OQ13f7!v]@;!v]j`!v]O`O3S3P!v]3P!v]G!tgTa!tgOaO3S3Q!tg3Q!tgC!xDWcO!#:uJ!ucNc!ucOcO3S3R!uc3R!ucA!t_Rd!t_OdO3S3S!t_3S!t_>!wBZg!|`O!uaKf!uaOfO3S3T!ua3T!ua8!tNJg!tN3dQ1N!#;Y$U!tX%1?Q2SQ2T!#|}$UO3S3!tj7gO3S3W!tj3!$$c,Q13Q2{Q2]Q2^f!$?|$3X!t|+!wYYkO!#:MR!v'@i!v'83!#:P'!v$'4!v$&!u}6jO3S3Y!u}3Y!u}:!$%M%!wx0!t1%5!t1=kO3S3Z!t13Z!t1:5!t1,!w'Zo!w'Q!u6%7!u6=nO3S3[!u63[!u6:8!u6-!sr5oO3S3\!sr3\!sr:9!sr'!v$Zs!v$O!tw1q!$EA$!tt-!sA+rO3!t~:<!t~+!s_8s!s_<=!$0=%!u]Yw!x_Q!td2u!td<@!td-2Q2}Q39!tmW{O!#USG!t,%2Q2~Q38!t6Vp+01@!t9I!t0%2Q31Q37!t9ZD!t9H!t0&2Q33Q36!t9ZH!t9I3Q36g03;b!$0-+!$N>$2K0p,3LBKO4Q!$0R4!$L}$!$0T$3]fZ!sZ+f0!x~$p,1kfcO2g00Y8S3^!yP+p+01K!yS$!#ez$!|O%YO2S3_!s4&!y~-p+01LO3S3`!sJ$!zQ'Q3^!$-2,!sd%a!sr'!$N9,!sy0!sV0O!#FY/S3bg02FJS3cQ!$FV&3d!$4D%1zO2S3e!t,'bO2!s?'{!sl'S3f!s/'g!sN'!s\$hg01UhS3ig02G2S3j!t,%f1O3pB0000i282Ha!wW$8S3kQ3hQ3i!si'{!tt-!sF$lQ!to$!$QB%3mQ!te'!s8'n!ti'y!sM-oO2S3p!to'q!s/'r!t;&!tc$!wv$!td+!t^'s!t^03o!t^3tf1Q1sg01N]g01OC!uo'O2Q3eeS3uO1S3vQ3qf4Q!s3%wQ3fp-0p-!#Uk$!s%&g00FXS3xg00YiS3yg01=XS3zg01>DS3{!$F#$>mS3|!s1%?VS3}Q!s%'g01@5S3~O1O1S40O1S4!s0$2O2S43Q!sf$Q!sa$Q40O2S44!s:03}Q!sb$2S45!s9'~O2S46O3O3O3g01A^S47!{4$IMS48Q3yO1O3g00ZUS49!s5$g01BJS4:!t4$:!tu%BhS4;Q1@O1f4Q!sA00[5S4<Q1@f4O2S4=f2Q!sP&O4S4>f4!s5,O4f1!sc/Q!sy-!sh$3O2S4?O4!s[/S4@O4g00[SS4A!s:$g00\1S4Bg00\US4C!s;']@S4Dg00]_S4EQ4Eg00^?S4Fg00^_S4GQ!sQ&Q4DQ!sG$Q!sB$_CS4H!uA%a8S4I!x7$:O2S4Jg00`QS4KQ!s<&9Q1;!v}%L!tb$a[S4MO7S4NQ1IQ4EO1Q4B!t57Q!tL9Q!tG'_nS4O!t1$YO2S4PQ!tB,8Q2!tB$O4Q!t:%Q!t:Bg01EVS4R!sB92@SS4S!sB7f6O6S4T!ty@Q4L!ti,2dO2S4U!tg&O7!uzD!ta8Q!t\:7O6S4V!t\BU!t\$!vX$2!z=$W!t\6!sh@Jg01F:S4X!sm&1b!w1-YO8!s$%g00b]!sm,FO2S4Zg00c?f0f2Q1sQ2MQ2OO!#G8$Mg00e1f0f2!#9O%dg00e]!t,$4f1O3O4S4[i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x!#;G$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__p!s^%@i2A4__p!s^%A!#4n4Q13!u-%S4\Q13Q1Y!~5%]Q12f6Q13f4!#^S$S4^Q12f8!#^F%!$W`%6f!#9N$!#Yd1!#Yp0<!s+$=!s+$>!s+$?!s+$@!s+$Af0Q!$J?$14fmO!$CI,fm!#['+p,1kf9fHfep+01AO:i2B7__arith!vN$Bi2C7__sat52!s7$Ci2D!s7&0!s7$Di2E!s7%49!s7$E!s='F!sN&1!s7$F!se'G!s=&3!s7$Gi2H!s7&4!s7$HQ1cg02EoS4_Q3pQ13Q3o!$Mo/4`!#;<+Q3^Q3`Q1YfIO3S4aQ!#>s:MO3S4b!#>%/S4cQ3aQ3bQ3dQ3gQ3kQ3lQ3mQ3rQ3sQ3tQ3vQ3qQ3wQ3fQ!#83%Q!#8+%!#6X&Q!#6L%!|-B!{{%!xr$dQ!|4,zO2S4e!|7&Q4ZQ4[!{-%!zz%!zq%Q3ef!w2%B!vb%!w#%!w3/!w$/!vu%!vj&4aQ!u\P1@!u_5<Q1@f!w?$f!ud,!#7FTQ4dQ4KQ4J!~v+g!#3c+gO8!uu;!}`%S4hQ!#bl$3J!{k/S4i!$m7&2K0O!zc%BS4j!vISO4g03=Y!#FP-2AVO!#rF02L!#H#&@g03?Q!sT,g02<U!ze-!vN$k!#BV$f0O2S4l!#F\$4l!{3/!~b%mi2I1k!u_$IS4n!tC+4nQ4`!#p=$4mQ12Q3J!tN+Q!t++!t9$o!t+&!|90O2!sf&!~d$3O2S4p!sg6!zU$q!sg&q!sg2!sU55O2S4r!sU&r!sU/!t<&!sU17!#Y?$3!s5&8O2!sY/g00f<S4s!sY'@!se%f0!sU&:O2S4tO3i2J1z!v@$Jf1Q3o!#KQ%6!t<&3o!sV&9O2O3g027@S4u!s{$tQ!#76%!tE/!sp-f0O6i2K2E'!xw$Ki2L3LE'!sH$L!s+$Kf1f0O2n20010!s#$12!s/&i2M1H!sK$Mi2N2_!s2%N!sW=!sR'O2k!t1%O!sR%i2P1x!sW112P!t0$Q1e!th$QO4!xr$pQ4`O2Q3^Q4bQ1YfJO3!#5M;N!#TE%!#M?+!~iK!#:p23xQ3yQ3z!#Gd0!z:$v!s:&44Q46O3S4wO3Q47O2!#3R&O3!#3T+!#F6-!s+%?!#E~-!#G>0Q4=!#FC0x!s51y!#G2$<Q1@!#<\$zO4!#4RCQ!#E<^!#@y$CiS4{!#E1&WO2S4|!#7k&!#CDY!#D_B|!#9+,=O2S4}!#6E'~!tDF!#7>E!#Hj'!$]4$50!t/'51!#D3J!tr$!tg+52!#C~&!#8%@!#B[$!#BS$!#BK$!#BC$!#B24Q1Yf3O2S53!#3+%1f3O3!#B2%6f4!v9%54O2Q3LQ54!#AvXf0Q15!#Af+p!%'J%k!$^U+fJp+01[p+01_!#9n$!uM%!#=6T2of:f0O1Q30Q26Q2sQ2v!#Z~YR!#Z~EsQ!$ee$2pQ2r!t6ZT!t6ES55f0!t3%g03?o!$zM9p,1gp+01Up,1k!t%$!vk$g03AiS56Q3]!#\W,}Q1B!$zw+!$s?%57!#\h/f;O3O;Q57Q1uQ1QQ2[!#>Z$O2g03BCS58O!%+k$QQ1RQ2[f!sc'!$mM$O2Q!sH+2g01Y1S59!#6J$O2S5:Q2A!v'$!$%5+!s:%!$%5$1Q2G!$|h-!$%:&f0O2S5;O3S5<!se$U!#n9+2O3S5=!s6+!yl$O3S5>O3S5?Q26!{[$R!#e=+3O3S5@Q17!#R,%S5Af5O2!#J]$5@!#]^2i2R2gh!{=$Ri2S2b'!s2$Sg03CiS5Bg03EZQ5Bf0!w\$O3S5C!tr2g03F1!v<$3S5D!ty0ZO3S5EO3!yV1!#q#Cp+01\O3S5FQ1o!vP/S5G!#ub&!up'g03GeS5Hf3O1g03IYf3!um%I!v5$Sf0O1f5!#@7$3!s9-4O2Q!s\%!z`3!v;/T3blk!v0$TO2i2U2hi!}N$Ui2V2lo!s2$V!s+$7Q12!x\&!x4+!x#2YO3!u/+5A!z=%Q57!#_[%5J!yr$S5K!ty&!zA$5JQ1[Q57!z:+S5L!x5&S5M!#4a3R!x+%Q5BQ!wn+!wZ2X!tT$!wWI5EQ!w83!vv/Q5K!vw4Q5L!vx0S5N!v{9!vt%!#3iYY!#4yE0!wU,5?Q!vKM5>!zoX]O3S5O!vN-!uoB4s!uH$G!#h2'FQ!#3GF!#y|+!#38$P!z&9^!z&4!%:[%T!}k+KMS5QQ5:Q5:g03KhQ5:O1S5Rg00O?S5S!sO+LDQ14O4S5Tf4O5O3!$sP%\O2S5U!zS$!zp0U!#jo/58O2!#3~5!wG/i2W1o!vH$Wf1!xR,ZO2!xY%6!x7'!ub-5O!uU@Q!uP'Q5RQ5T!s{,^O2!u93V!u95V!u9Sg03Lb!#:cA[!#:c&ZQ!#oD1[!#oD$X!#Hu=\!#HuEc!%%{'5W!#lV'!s7$!${t&!%&:'S5X!s/'Y!#lC-Q24!#lB35Z!#lB/!sk,!uq$8S5[!tI'=O2S5\!tI-=!tI,>!tI,]!s/'^!tI1=!tI5_!tI1>!tI3`!#Kc85]f7!#mU$5aQ5Xf:!s3&b!#K}D43Q4wO3S5c!#Kg1S5d!#Kj8!#jz%2Q!#K3&@!#K%E!#i?DQ!#JGzL!#ik/!#IC&!#\R&O7S5f!tID!#Z7,!tT:g!#J%DKg01DPS5g!}g$e!#L'&!%%5'5hO3S5i!tg+!#JKp4\Q4]Q4^Q!#X@$!$DX&1Rf5!tR/j!~U6!~a1!#JE?3Q14p!#}]&!#JO'+01D!#e:1Of^f{!#JI/i2X!#c~%6!s7$X!#J0$!#JB,!#J`Gi2Y!sm&5!s7$Y!ss%i2Z!s=&7!s7$Zi2[!s7&8!s7$[O:!%IH$4mS5kg016ZS5lg018GS5mp,2stQ5>O2!#@V%1C!#@V&n!#6N%g01:5S5oQ14!#U7$!#;741?Q5kQ5lQ!sw+O!sw%!#7t?f0!#7i'S5p!%+|$!%P6$5q!tS'rO2S5s!#8$&!tS+!#9\%0!#8_+\O2S5t!#7+$6!t_6F!t_FQ5t!#9K+5r!#9%%!tF/!us83Q1RQ5pQ34O2!$/1%g!#aO$!tu&U!tu,]O2S5u!u#%!#Ij'!t_>u!t_,!t,-f!t,%g01VcS5v!#BXV`!#BXBp+01^Q5v!sz-!%St,p+01_!%Sw-!sG$!$T[$3!w/-RQ!%Se$!#;K/`O3S5wO2!$2f%!x%$xQ!%Ro65x!%Ro7Q!%Ra&!}W$0!u[<_O2S5yQ5yO3S5z!#D/I_O!$=|/S5{Q1pO3!vD1fgg03NV!sy$uQ1B!v8,O2S5|g03Pg!u:$!%=l'3oO2!s2%2S5}O3Q4_!vp6h!vpIiO1Q!v`3~!v`9~!v`8S60!vc2S61!vf,!vK15{!vq$NfhO2O3S6!sf$3O2S64O2fGfA!#k]'fEO4!t}$ZQ1YQ!%8`2!|L$!%=s-!#[2%!sS$2b!%D`&[!#f;2!%^\%+01e!|C&!sX&!s>$!s[3fHfCO1Q35g03RV!w#1bfk!w#'Q4uQ1uQ5}!x/$!yN%G!%MN$!yU'cO2S65O3i2\1m!tZ$\p+01a!sU+Q5}!sV/bO2S66O3eQ5|f3O6fg!z1JbO3S67!z4$3st2!$E3,kO2S68O3efcQ!$As'k!$H8&69e!#EZ2!sq$:Q1Yf_O3S6;!#E`;cO3S6<!#u~06=!#Ef<fO2S6>!#DC,fO!#DC'!%G6'S6?!s/'@!#DC0f!#DC36A!#DC0g!#DC16BQ5WQ5YQ5ZQ5[Q5\Q5^Q5_Q!#D[<Q5aQ5XQ5bQ6?f=!#DZ$6CQ3fQ4hQ4if0!uw/24O3S6DfqO!#sQ%!#;t$!#=9^!#=--!#<{$!sz%i2]!#=%%!#>Q$]i2^!s7%6!#x=$^!uz&6:O2eQ6;Q!wO86>Q6@Q6AQ!v8aQ!v1%1!#xO5!#xED!#hD\P!#jV3gO8!#kgaQ4{Q4d!#hU&6E!su+6E!#E7DQ1@Q3_!#y\'!}a$@f!%Ju&!s3$!$E{$!#DX4f0Q2YQ6!${:$fAfmO!$$r$!yZ~!s+$]!s+$^!tl%!tQ$:!$Gr+e!#5$02Q3n!$B,%!%[W%!#:\'\!yy~!yy-!#Hx2!#N7:y!$:a/6F!#N:%S6G!#N=e!yW@!$8F-X!$46+6H!s}C!#Mq~!#Mq/Q!#O7'S6I!#MQ~!#MQ+f5O2S6J!#MDfNO!#MD1N!#MD1Yfhp+01F!#pj4!|S~!|S%S6K!|33Q5}O1S6LO2O2!#=Z&!|c16!%e2'b!|Z~!|Z=!#7XU!$>CO!ug$!zSE!$>57Y!zUH!zC+2f1!%Yq%!$:j'1!$:j0!y{'@!$:@$!yP,+01a!#6p~!#6p66Q6L!tm$!y/9!#O/&!#B0%S6M!%bC%!yC$R!%nU-:O!$]F&!#O3$l!#P:,\!#>;~!#>;0!~d,!yj3!#7<$>f1Q4?!#^AE!yE?!#[Z%g!yQ'PO3g01CFS6N!s?$e!sH'0Q5h!$MJ$!#79,VO2S6O!#5V'P!#=u+P!#5YT!uj0!wv'f0!#<-%Zf1Q1Rf2!wh1f3O!#o|'Rf1!sR+2Q1Rf3!#\M,6Q!sU$4!z|6!#5y/f0!xc&}O1O!%#5,!$Vb,6DfFO!#[%$!{C~!{C1!z|+!#?5$S6R!#Z+%!#5g$S!sB$L!z|8kO1O1S6T!|#>!%lg&!{J~!{J:!#6,U!#>nE!$?~'6U!zP,U!#EEF!v+$f0O2S6V!s3&!yT$W!#E31!$HQ+h!#Kd~!#Kd$!s+$!xy/YQ6S!x=;!$fM'!#50%!#ES&!xH%fR!#Eq,!$va,!#<;:1Q!s%$!sr&^O2p,1nO2!#nZ%!#F$~!#F$@!#mb0g01QRS6X!xq$3Q4vO3!$[L242O1S6!|I$Z!sB&!sV$g01R;!s{$YO2!s`%4w!#5>&!$;>E?!#GA0[!$Zn+!$Zh+xO4!#7La!#73$4J!#7O&!$8/&2c!#53$\!#7C%Q4Xg02GVS6]!sN$eg00@cS6^Q2eO1O3S6_!$:{I!|H-!#@FQ!#PxD6\!tS'4T!$;7g!#HQ,`!suf!#:p,a!su,!s^>g01E3S6b!wq$b!wq&!#ps%^O2S6cO3Q5e!wf$Q!wa'Q6^!&+K$3!#C1&8!$<Sq6Q1Zf0Q6QO2Q2gO2Q6WQ12Q3Mf6!$<E$13Q14f6O2S6d!~L+f5!#c,$6!~E+!#K';!#K1F2l!#Jp0p,1n!#6=,B!#J~$ap,2N0!#K'$!uc%!#Df~!#Df1!#5;$6S!#572!#5k&!tj$!#MJ%!sD$e!#E14!uM%!x[$e!#<<~!#<<?!s%+!#Tw3!#4G8=!#4GjP!$d/&1O2S6fO3S6g!}O0!#U\e!sri!#Fh'6cO3S6h!~N$g!#5kJ!~mIQ!s}%!#~$+!~5Z!xA01!#js%f3O2S6if1!#Fw%Yf2O2S6j!zE%f!#mW$!sQ&!$<<$3M!sB&4!~7%5!#V7Tf0!#l:+p,1k!$Gy-1nfCfhp,4NFI!$C|$O!#zv$!#AH~!#AH16e!#AH<!$7RH!#lD'5;O3S6kQ!$7S7f!$7SAp+01gO3S6l!#KP&!&4_%!#{t$O2S6m!#r@%!wZ$!sf$6m!&5+'!x'%!$4p@!#CO%7!u;&!ty;e!tyF!}_$n!ty+6S!#}k%6oO2S6p!tx5p!w,$!ttG!#Es:!#~3+3st2!u$0!}G$qO!#~D&!#TO-!v],r!tc'!$#P0\f5!t+667!st,RQ!uL%s!sg4!ty9!&3#$!#~='Z!#J%%!#8m%!#88$tQ1[f2!x#%6g01I[S6u!sU'[f3!$L@'!se%!u7$vO!#xb&!&Q+1!s%8aO1!s$9S6w!wC1i2_3off!wD$_!#9o%!u;+!tx$!#x4+!#t@1e!$:t$b!$:t1!y0&!t5'!#:_~!#:_D4z!#:_33Q4=O4S6x!#XQm!#:n'50O3S6yQ6fO3Q6c!#XD%!#Pg+z!#Gge!#E`Ef!t?+{!t?D`!#:;H!u_0J!#Em$6yO3S6|Q4X!s?-iO3S6}!#:br!#Wm$v!#ZW$!$%E&6WQ3MQ3LQ16!|M%!#i[&~!|I&6!#47$Zf4Q!$87Xf0p,1nfD!#:\0fBfk!#EP,!#:V~!#:V5!ub%\Q!~r%!&;q-1Rp!&[,&!#]U$70O2S71O2g03THS72Q70Q2z!sY-3^!}g%fcO3S7!~$2l!$#+074!#Zz~!#Zz\!|B/!$sMD75!{/$V!$sM276!#Z?/l!#Z?~!#Z?573Q!v~~!v~&!#w`=!#w;f!#v^r!#H`G5h!#6d$!$Dw+!#vJ|!#G6&!|o,7Q5jO!#vPeRO!#vP1R!#vP1]flp+01J!#vP~!#vP9O5Q13Q71Q34O2g03U!#40&!#6c$!#rE%YQ6wQ3^!#3<$fdO3S78!$3k;h!$RM1S79!#3b~C!%'Fd!%';$!$-k'!%'0:!%Ac%YO2!%'8/!#3F~!#3F%8Q!vb~!vb'!#=,/!$xa93}Q6YO1S7:O2S7;!#de&ZQ5c!#dNK!#C8/5!$x-%5O2S7<O4!#dj-f1Q!#CPc6}Q4K!#d[9<O2!#dS%S7=!#UFJz!#CJ_7=Q4XQ!#eIm!#D3l!#Cr/P!#c2%6wO2!#bl5!#7#Ti2`4__x5!s4$`Q!z&213!#bv$!#wW$!#t`+!s<%77!#Q&'!#DY$if4!#DY&!#N#$!#x-'6!sd02gO2Q53Q3OQ!#cT%RQ1Zf6f7O2S7>!#5:%!$aw%Z!#5=$!#DxA!#8MH`f0!#81/nfF!#E<3DfGfm!#E@,;!v_$!#8E~!#8E/i2a2H!#4u$a!s+$Mi2b2OF!wg$bi2c2O!$C;$c!s+$_Q!#PH-!#UI$6Q!#R9$6oQ!#Qz+!#Q;2!#Q4$!#tG;fQ59Q1JQ1@O2S7?O1S7@!#Z,%7?!&nA$!&mR%7?O4S7A!&mf/!s:%BQ!$ig&Q6qQ6rO4g03UbS7C!$H%07?!sO$JQ1@!'&T$1kO4O2S7D!#V1&g03WM!$g1Abp!$g1%aQ6KO:Q1?Q!u%/7AQ!t_07Q5JO4Q7C!$ub/7EO6Q7D!$YP;!sx>!#Xn-dO!$W-&1\O2O4Q!s~+!uF$Wf0Q65!u'$!$Xn$!tw?qQ1!$W=?65!$kC0!t</f0i2d2S!zE%d!s+%!v7E6s!v7$!wk-7D!#Yr+p+01[Q1v!$Sl-!#k+1|!w|%!#yf~!#yf/!$hMA6ZQ!%53D!$@y$!$0rF!#H49!%0~JdQ4X!#h?-!#:VC!$haX5e!#XU/!#:rEH!tX[!%Q_BJ!#vJ21aO1O3S7F!#Y%&7G!tnE!w#/!#zn\!#xA&5eO3S7H!#E1'!#>[?HQ4XQ!t|+!#xMeB!%Q7;Q14f2O2S7I!#FU$f!#`c+12f5!&'Y$1O2S7J!#<i%Y!%,a$2f8Q16f3!&t1%Q6d!$]D&4Q1Qf5f6O2S7K!#8n$7K!sM&!#<:]!%Qh,hQ3p!#m~/k!%Od/f5fW!#y2$i!#<A~!#<A9!u}-x!$6B$7L!u|&L!u|&!#;L8~!#4t~!#4t2Q1!$E#ngQ7GO7S7M!|A+7M!$5jG!%MC$6f0!y]'!%L,%6f1!yH3!$5t%}!#SF,e!#Z^~!#Z^5!xH,}!xH&N!xH&N!xH@!s]'!'2}$!sY%!'31&zO!$TH~!$TH5Q!#:U9g01@TS7O!s1%A=!%d[$PY!#XU'PQ44O3Q46!#OFO!$4z&3!#O6,!s2-S7Q!sA01Q!%HlF!#92E!#8pB{Q5h!#N<I!#8XE!$T}EXQ!%Zb'!#7x&!#7tL!w{,6j!$]C+!'9]'!$Tr$4p!#78%z!#6i;!#6]1!#d<-!$Rf$!'+6&!#6>$]!#6>$!$zZ$!|t~!|t925!|t&R!|t&R!uQ&!|t;!';f98Q2eO1S7SO1S7TO2S7U!}'F!$iq$7TO2!$in+!s4$!#[E$7U!#]n+V!#;x%!$ik-7T!$ik2!$ih/!se,!wP$8!~Bo7Vf@Q3uO1!#86u!#BXQ2<!$9|-7!|Vi!t//7S!t/0!#9kQ!'3I$!#9k-!y1'!#9k/!'3$'fR!#9h/^!z|-!{x~i2e!$mH%!%jC$ei2f!s7&!t\%f!|B-9!|B&W!|B&W!uI&!|B826Q28Q2@O2!#MX~!#MX?!$W$9zf!#f;'!#M9E!yd<52O7S7X!#K0Y6`!$^j:4O6!{4,g01SH!sg87X!sg;5O6S7Y!#8W$!#8UK!#I?7!#Ay,=!{4'7If3O!'<j&7IQ16f2!sE&!$7J5!#8c0!#H6,v!$BA/!%X$,Pp+01a!#8f~!#8f5!&]`%!#B_$A!{M&Z!{M&Z!ut-!$Q=$7ZQ!'LH06L!$r=%!#7f$WO!%'[%!|$'OMi2g3S2!#^K$gi2h1U!s1$!%u;$hQ4_Q61Q64!ss$0Q!%0J/!%0S1!&`D1FQ1GQ!'^<%f3O2S7[!$~z&!#N<$\!tw,!%ND9=!&Dl/3UO3S7]Q12Q!&GX$!%n2$26Q!&63,Q7[O1f0!%XE%!s@-}!s@1!vT&!vz%Sf1!%S3$Q16f5Q1!%1;'3XO2S7^!w'+!%,n'!sE%2[Q7[!'Mw%7_Q58!z%%!sl&!sP$7_Q1[!tI$!%5t'!s$1!{E$5O!%3S1O2i2i1g!s3$ip,1gQ!%4d5!w75HQ!vt'!vFD1CO1S7`!vI9!sC%a!vL-S7b!vO4!%H/$f4Q!v@@1Cf0O2S7cO2S7d!%Tz$7e!sc,!vF&dQ5q!vA&S7f!vDI!#bh$!%6q+!v/765!y}C6q!y}4!vZ3!us6!yX$6f3!us17e!s?-!u<Bfj!u1$!u$56!u$D7!u$068!sW%69!u$<kO1f!tt$6f2!we&kO1Q6T!tg%S7g!x+3kO1Q!wz%h!{?%!se,!ww%h!ww,!u^9p,1kQ4_!uO,!%2V'aO2S7i!u\C!#fk-!&\-3dQ1NfjO2O3S7!'O/$!%2K&j!%2K&7kQ!$uF%!{c17`p!&B1,7l!s@-a!s@0mO2S7n!vf0j!'LB%!#T[$R!s9&!$gA%j!$o?$!vo%o!vo3jO1Q5nO2S7p!vo%!sn,!vo%p!vo3S7qO2S7rO2S7sO2S7t!%Up$`Q4_Q7jQ7tff!s1$kQ7sfbQ4_Q3nQ7rp,2K0!s?$nQ7qQ56Q7lQ7mfGO3Q4uQ1FQ7i!wY$2Q!xf95!t<$u!xf9u!tu3!x\$W!{/'!{2$7J!sz$Rf3!u\%R!#_7$!#J\+v!sF&!%<m%R!%x9$O2Q13f3!#8m$w!#K#%7w!sR&4!tY%R!sG%!sr'g03YKf2!sg$3f1!%xw/!s-%0i2j1p!tt$j!s+$\i2k1n!s1$k!u,,7vpB1!sI$112\!s+$kf0!$+=&!$8g'!&fE,S7!%BL,Q72!#P\$!$oI6!#E89!#E+[3fQ75Q!$7@1!#[`0!#?|qS7y!u=w!$6w~!$6wt6I!$6B|6J!#Wc7!#gHC!$6'-KO!$6'1K!$6'1V!&:,$C!$6'4!yErO5O!&9k$!$X{%!|U$!$MI,1RQ!|K/O2O2g00T]!#Z91!z3yQ!&4r%!ujs!%I@$4Q1\!$O{$6<Q1Yf`!%cd=dO!%cdC!u^_!z&/!s%+!$4J:3}Q7:O1S7z!$R3$!sD$7;!$qv%!#d+$!sb87z!sU+!$rk'4vQ!&O:&!#df1!#dh:=f2!$4}%6O2!&NG,7<f3!$5N17!sO&7O2O4!$eJc!#tc%!$1r$!$eM$cO2S7!&-D';O2S7|O3S7}!#dkI!$C#E7}Q7{!$C#%!$PP,!tD+22O2S7~O3!sM$!tFK!#wZU!#wT$!$Tc-!$fR+OO3Q4PO3Q7}O3S80!$Th'!$gc+!#{fCX!t0080!um%6c!#^`7!x,WPQ4KQ7{!wam!wV&O!uq$S81!wa,!x%&~!%12/!&2,'!#:'Ca!u_a!zf$7!&5e4R!xzO6I!wyG!$Jc+0!wn/!yvc!$?''81!yi$O3S82!ykf2!yk6!$<a0!#=HY`i2l4__x6!s4$li2m4__x7!s4$mQ!#6]7!#86$6~O2!#;@&Z!#~W$!#Up$!s6&7!s6%O!#S;1R!#G:$!sP$YO2Q7>O2S83!$=E$!#Pg'!sS%83f6O!%`q-3Q1Y!'kl$!%7#&7!%7#'8Q1Rf:!%7S16!sR&4!&Di$!s0$!'ib&2Q13f7!s?%6!se%7f9!t9'!u&,f7!t:&!%Mo&Zf;f<!sN%S8!$p1%!sl,!u0%!t5&!u0&O!$>rJ!#ABB`!s+$l!s+$m!$?+1!$>~,!%W{/2O3!#N|%{O1O1fBQ1Sf{O1f?f@fAfffDfo!#Ad$>!yF$!#Adw!s+$!$?0%Q12Q!#PK81!$n/3aO3S85!w?%5r!w9%6!$Cb-!#Pk'86!#Nt$!w:,e!t7C85!%lF+O2S87!#Ql787!#Ou2e!u8K!$;k27i!%mc0O2S88!tC98!tC6G!#Fv,`O6Q7qe!#>\$!s$/!}p$8!s+$0Q4_Q1cQ63fCQ4_Q5zQ62Q1sQ1FQ5yO2fd!s['i2n2E!#Mr$n!s6%o4SPAN!s8$oi2p2K!#Fk$!&^W$pi2q5NOGRP!s5$q!t<$N!s+$q!&L,&11100001!&L^-r2F!yD%ri2s3MP!&M9$si2t3GS!#vN$t!&Lm11!&Lm2f0O1Q2vQ12Q2tQ2uQ!&>n$!s1$!$ne1U!$ne$R!#Eu=V!#EuP!#Ei8XQ5a!#OP2!&#b2vQ7OQ1@Q7PQ45!$RkQz!$&&17Q!$&L0!#DKC~!#=,C!&LFa|Q4{!&g'&?!%Y+'!#>mC!$Q2+7Y!#:dY!#Q$1!|P$=!$O>$!$&/$3!#mF$4pf7!#6qQ@f0!&9zP65!&9pB!#7I-A!#Qm-CfUf=!$mj/i2u!#x\%!u}%ui2v!s7&!%}m$vi2w!s7&!%J:$wi2x!s7&!}c%x!s='y!s=&!#r8$y!se'z!s=&!t@%z!t5'{!s=%7!#p@${i2|!s7&!#zF$!$G}$Ni2}3E6!$Jh$}!}kG!sD-2!~z$!s'$i2~3S3!t$%~i305GSC4!t_$30i313P2k!s3$1i323K32!s3$2i333KAI!s3$3i343TB!sM%4!&>tY!'aGEe!s/$gi353UNDpB0135!unC!s+$~!sL+1!sL9i364SMO!sz%6!sTE73S16!sS$7!sSC!s+$oi383B!sY&8!u&Ci392B!s2$39!sRE:2Hk!sR$:!sRE;2Hr!sR$;!vVH1!uS7!&]o$!sL%!#9a<!t@'<4AVAI!tB$<i3=2!s2&=!tzE>3Hgh!sS$>!t{H6!t{e?3ML!w>%?!xrE@3SC!vk%@!t$EA2FB!sR$A!t#EB2L!vC%B!sREC3FR!tS%C!sSED3AV!sS%D!sSEE3MSL!sS$E!sS=i3F2FG!~V$F!s+'012!#4B$!#A?$2!$8C$?!$Y<1!+R1&!+RG,!s9%Q!+TA/sQ1f!s=1!#r+'!s;-!sZ,g01VD!#40Q!sj'!&KyA1!$DR$i3G3Heq!ud$G!ud/n10112W!#6[$1200!&{C%pB2!v&$212W!sV%i3H3GSC!v{$H!{oEI4!#77$013I!sT?2120i3J2FA!tk$Jo").
Qed.
End FASTFACTS.

End CANSEC1.
