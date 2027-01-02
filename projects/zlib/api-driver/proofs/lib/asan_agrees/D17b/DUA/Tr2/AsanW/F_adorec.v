(* reloc14 df517b52cc2a49ee67635857f46ba667 *)
(* mmap-port (the reuse walks;            W4's walk against its bridge pieces, which are on the free list): W4,
   Quarantine::DoRecycle(c, cb), against ARecycleS r6's dorec_stmtA (r6d's with items (l) .. (w); was ADorecS.dorec_stmtA2), with
   prim_stepA, batch_stepA and sec_stepA (ADorecS) as Section hypotheses. DoRecycle pops the tmp cache's batches; for
   each it calls QuarantineCallback::Recycle on every chunk entry in array order, then LocalCache::Deallocate on the
   batch itself (the batch is a primary slot of the batch class, so the LargeMmapAllocator branch is not taken). The
   loop invariant is ADorecS.DREC, with the batch entries not yet recycled as its pending list. NEW.
   r1 (       , the release path,                     ; ARecycleS r10 / ADorecS r4): the loops' continuations take
   AFpZone.fpk L (W5s releases its chunk's shadow, exactly, AFpKeep.fp_keep; DREC carries the rest); what the loops
   carry across a step (the stack, the tmp cache, the batches in the primary space) lies above ATOP's shadow. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Arr InitMem ITree Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require Import ALayout AHeapP ASec ASecFacts ARecycleS ADorecS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import FrameShA.   (* r2 ARepFrame imports shad_div from FrameShA (   ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*              addr! for relabel sums in the walks *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpKeep AFpZone AFpZoneS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import RunDraw StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_F_adorec () := KReplay.lz_vm "##X-I<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr25AsanW5ABase7alayout00I47Corelib7Numbers7BinNums1Z!sD/4Init9Datatypes4list00I9!tbUSpec8AsanCtrl6achunk!t8?prod00I45stdpp9bitvector;definitions2bv00K!uA=N02!sD=8positive!sKI3!ukfstate!uk45Logic2eq00C!t2e_nresC46Stdlib5Lists4List2InK!w~k2!t/74inclC!x?;3appC!{2h6AHeapP=sec_!t]$s_of!t_76filter!tDp6is_secK!|0A2!x7V3Lib5Frame7outsideC=!u/g8F_adorec7CANSEC16drec_W!tq`3ivl!{,83and00!u0z<!v7&_app2K!#3A@1C5!y$&6ZArith6BinInt1Z3subC!#3^?;bv_unsigned!#3e=Z02!t3=addC!#7am4al_t!#4VF1!tDo9AINSTANCE!s|o<al_space_beg!#5Ic<K_SPACE_SIZE!std=!st'EXTRA!ulsptr_array!yN=mul!#3cA!xPj9ARecycleS6farr_W!s}s7slots_W!#7A68flat_map!tCs5sec!uAu9sec_hd!vCl7ADorecS7sstep_W!#6-y@!#6-&!w4{7LDA_STK!},[9AsanEmbed4shad!sme5shlenK!#:8;1C!sA78eq_ind_r!sD83not!}f<2le!sB>t!#;j74True00I!{~'9micromega:ZM!s1';!ss%!u|$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#J+<uni!t\?4kind01!t|F7!sJF5!sJF4K!ulL!te77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!w,A!smJ5!sm<6option!u%G3!y$<8B!v^&!sH6!|5-CZ!sT$Checker_soundK!#Mv:1!yw=bool!#PZ-!sF81!tZA=!tZ0!sR6!|g&4fin!#E-@1!#3>75False!tt4!#3[-1!#9@yD!#9@&!#;O&incl!#J`_6sub_fp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac norm_addr H := match type of H with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in H end.
(* an array word's load (as in F_aqcrs / F_alda) *)
Local Ltac aload ST8 i AEXPR :=
  lazymatch type of ST8 with u64arr _ ?mm ?A ?ws =>
    let RD := fresh "RD" in
    pose proof (u64arr_read asegs mm A ws i (nth (Z.to_nat i) ws w0) (wa AEXPR) ST8
                  ltac:(apply nth_error_nth'; rewrite ?upd_length, ?length_map; cbn [length]; lia) ltac:(lia)
                  ltac:(f_equal; lia)) as RD;
    step; clear RD
  end.

Section CANSEC1. Context {rc : runConstT}.

(** what DoRecycle's calls may change, apart from DoRecycle's own frame and the tmp cache (the batch slots are not in
    it: Deallocate pushes a batch's index, it does not write the batch): the callees' frames below [sp], the thread's
    caches and stats, the allocator, the region infos, the pointer array, every free array, the recycled primary
    slots [ks] with their shadows, the recycled secondary chunks [cs] (mappings, shadows), the headers of [hs] (the
    array's chunks: the swap-remove writes the moved one's) *)
Definition drec_W (L : alayout) (nres : Z) (cs hs : list achunk) (ks : list (Z * Z)) (sp : word) : list (Z * Z) :=
  [(bv_unsigned sp - 4096, bv_unsigned sp); (al_t L + 208, al_t L + 3168); (AINSTANCE, AINSTANCE + 728);
   (al_space_beg L + K_SPACE_SIZE, al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA);
   (al_ptr_array L, al_ptr_array L + 8 * nres)]
  ++ farr_W L ++ slots_W L ks ++ flat_map sec_W cs ++ sec_hdr_W hs.

(** a batch's entries, in array order: qhdrs lists the chunks' headers last chunk first *)
Lemma qhdrs_rev : forall L chs ks, length chs = length ks ->
  qhdrs L chs ks = map (fun e => qhdr L (fst e) (snd e)) (rev (combine chs ks)).
Proof.
  intros L chs. induction chs as [|ch chs IH]; intros [|k ks] HL; cbn in HL |- *; try lia; [reflexivity|].
  rewrite IH by lia. rewrite map_app. reflexivity.
Qed.
Lemma map_fst_rev_combine : forall {A B} (l1 : list A) (l2 : list B), length l1 = length l2 ->
  map fst (rev (combine l1 l2)) = rev l1.
Proof.
  intros A B l1 l2 HL. rewrite map_rev. f_equal. revert l2 HL.
  induction l1 as [|a l1 IH]; intros [|b l2] HL; cbn in HL |- *; try lia; [reflexivity|]. f_equal. apply IH. lia.
Qed.

(** frames with no wmono (as in F_alda): what is framed lies outside W, where munch keeps the memory *)
Lemma wr_at_munch : forall W m m' A n, wr_at asegs m A n -> munch W m m' -> disjoint_from W A n -> wr_at asegs m' A n.
Proof.
  intros W m m' A n (Ha & Hn & H) Hm Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold wview. rewrite Hm; [apply H; exact Hi|].
  eapply disjoint_outside; [exact Hd|]. rewrite wa_unsigned by lia. lia.
Qed.
Lemma rw_cells_munch : forall W m m' A cs, rw_cells asegs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) -> rw_cells asegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf Hb] Hw] Hm Hd. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; [exact Hb| exact Hm|]. rewrite cells_bytes_length by assumption. exact Hd.
  - eapply wr_at_munch; [exact Hw| exact Hm| exact Hd].
Qed.
Lemma u64arr_munch : forall W m m' A ws, u64arr asegs m A ws -> munch W m m' ->
  disjoint_from W A (8 * Z.of_nat (length ws)) -> u64arr asegs m' A ws.
Proof.
  intros W m m' A ws [B Wr] Hm Hd. split.
  - eapply bytes_at_transport; [exact B| exact Hm|]. rewrite u64s_length. rewrite Nat2Z.inj_mul. exact Hd.
  - eapply wr_at_munch; [exact Wr| exact Hm| exact Hd].
Qed.
Lemma junk_munch : forall W m m' A n, junk_at m A n -> munch W m m' -> 0 <= n -> disjoint_from W A n -> junk_at m' A n.
Proof.
  intros W m m' A n [bs H] Hm Hn Hd. exists bs. eapply rw_cells_munch; [exact H| exact Hm|].
  cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact Hd.
Qed.
Lemma u64arr_app : forall m A l1 l2,
  u64arr asegs m A (l1 ++ l2) <-> u64arr asegs m A l1 /\ u64arr asegs m (A + 8 * Z.of_nat (length l1)) l2.
Proof.
  intros m A l1 l2. unfold u64arr. rewrite u64s_app, bytes_at_app, u64s_length, length_app.
  replace (A + Z.of_nat (8 * length l1)) with (A + 8 * Z.of_nat (length l1)) by lia.
  split.
  - intros ((B1 & B2) & (W0 & W1 & W)). split; split; try assumption.
    + split; [lia|]. split; [lia|]. intros i Hi. apply W. lia.
    + split; [destruct B2 as (B20 & _); lia|]. split; [lia|]. intros i Hi.
      replace (A + 8 * Z.of_nat (length l1) + i) with (A + (8 * Z.of_nat (length l1) + i)) by lia. apply W. lia.
  - intros ((B1 & W1) & (B2 & W2)). split; [split; [exact B1| exact B2]|].
    destruct W1 as (P0 & P1 & P). destruct W2 as (Q0 & Q1 & Q). split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_le_dec i (8 * Z.of_nat (length l1))); [apply P; lia|].
    replace (A + i) with (A + 8 * Z.of_nat (length l1) + (i - 8 * Z.of_nat (length l1))) by lia. apply Q. lia.
Qed.
Lemma u64arr_tl : forall m A w ws, u64arr asegs m A (w :: ws) -> u64arr asegs m (A + 8) ws.
Proof.
  intros m A w ws H. apply (u64arr_app m A [w] ws) in H. destruct H as [_ H]. cbn [length] in H.
  replace (A + 8 * Z.of_nat 1) with (A + 8) in H by lia. exact H.
Qed.

(** sub-footprints by pieces *)
Lemma outside_app2 : forall l1 l2 x, outside (l1 ++ l2) x <-> outside l1 x /\ outside l2 x.
Proof.
  induction l1 as [|[lo hi] l1 IH]; intros l2 x; cbn; [tauto|]. rewrite IH. tauto.
Qed.
Lemma outside_flat_map : forall {A} (f : A -> list (Z * Z)) l a x, outside (flat_map f l) x -> In a l -> outside (f a) x.
Proof.
  intros A f. induction l as [|b l IH]; intros a x H IN; [destruct IN|]. cbn [flat_map] in H.
  apply outside_app2 in H. destruct H as [H1 H2]. destruct IN as [<- | IN]; [exact H1| eapply IH; eassumption].
Qed.
Lemma outside_flat_map_incl : forall {A} (f : A -> list (Z * Z)) l1 l2 x, incl l1 l2 ->
  outside (flat_map f l2) x -> outside (flat_map f l1) x.
Proof.
  intros A f l1. induction l1 as [|a l1 IH]; intros l2 x INC H; [exact I|]. cbn [flat_map]. apply outside_app2. split.
  - eapply outside_flat_map; [exact H| apply INC; left; reflexivity].
  - eapply IH; [| exact H]. intros y Hy. apply INC. right. exact Hy.
Qed.
Lemma outside_sec_hdr_incl : forall l1 l2 x, incl l1 l2 -> outside (sec_hdr_W l2) x -> outside (sec_hdr_W l1) x.
Proof. intros l1 l2 x INC H. unfold sec_hdr_W in *. eapply outside_flat_map_incl; eassumption. Qed.
Lemma in_classes : forall c, 1 <= c < K_NUM_CLASSES -> In c (map Z.of_nat (List.seq 1 (Z.to_nat (K_NUM_CLASSES - 1)))).
Proof.
  intros c HC. apply in_map_iff. exists (Z.to_nat c). split; [lia|]. apply in_seq. unfold K_NUM_CLASSES in *. lia.
Qed.

(** each call's footprint inside drec_W *)
Lemma pstep_sub : forall L nres cs hs ks sp c kk, 1 <= c < K_NUM_CLASSES -> In (c, kk) ks ->
  sub_fp (pstep_W L c kk sp) (drec_W L nres cs hs ks sp).
Proof.
  intros L nres cs hs ks sp c kk HC IN x OK. unfold drec_W in OK.
  apply outside_app2 in OK. destruct OK as (O1 & OK). apply outside_app2 in OK. destruct OK as (O2 & OK).
  apply outside_app2 in OK. destruct OK as (O3 & _).
  unfold farr_W in O2. pose proof (outside_flat_map _ _ _ x O2 (in_classes c HC)) as OF.
  unfold slots_W in O3. pose proof (outside_flat_map _ _ _ x O3 IN) as OS.
  cbn [outside fst snd] in O1, OF, OS. unfold pstep_W, lcd_W.
  cbn [outside]. unfold QCR_STK, LCD_STK, RTA_STK, acache_addr, aregion_info, ARI_STRIDE, K_SPACE_SIZE, K_SPACE_EXTRA,
    K_NUM_CLASSES in *.
  destruct O1 as (O1a & O1b & O1c & O1d & O1e & _). destruct OF as (OFa & OFb & _). destruct OS as (OSa & OSb & _).
  repeat split; try assumption; lia.
Qed.
Lemma bstep_sub : forall L nres cs hs ks sp,
  sub_fp (lcd_W L K_BATCH_CLASS sp LCD_STK) (drec_W L nres cs hs ks sp).
Proof.
  intros L nres cs hs ks sp x OK. unfold drec_W in OK.
  apply outside_app2 in OK. destruct OK as (O1 & OK). apply outside_app2 in OK. destruct OK as (O2 & _).
  unfold farr_W in O2.
  pose proof (outside_flat_map _ _ _ x O2 (in_classes K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS, K_NUM_CLASSES; lia))) as OF.
  cbn [outside fst snd] in O1, OF. unfold lcd_W.
  cbn [outside]. unfold LCD_STK, RTA_STK, acache_addr, aregion_info, ARI_STRIDE, K_SPACE_SIZE, K_SPACE_EXTRA,
    K_BATCH_CLASS in *.
  destruct O1 as (O1a & O1b & O1c & O1d & O1e & _). destruct OF as (OFa & OFb & _).
  repeat split; try assumption; lia.
Qed.
Lemma sstep_sub : forall L nres cs hs ks sp st ex mb ms n,
  a_nres st = nres -> In (CSec mb ms n) cs -> incl (sec_chunks_of st ++ List.filter is_sec (CSec mb ms n :: ex)) hs ->
  sub_fp (sstep_W L st ex mb ms n sp) (drec_W L nres cs hs ks sp).
Proof.
  ltac2:(KReplay.run1z (kr_t_F_adorec ()) [] "#$Mwp%1p%2p%3p'2g0000g001FS1!s-$dS11g002DS12O1Q11Q!s-&g003NQ10Q10O2S13O!s8$ng004Qg004oS14Q!s%1g005TS15O1O1O1S16O1S17O1S18O1S19O1S1:!sn$69!t8,0!s%%g007CS1;!s1&]S1<f4O1f9O3g008eQ12g009<S1=f3f2f1O3!sB&:F!sB%:_S1>!s1%;<S1?f6!t:$<WS1@!s=%=2S1Ag00>FS1BQ12Q1=f4f3f2O3f5O3O3!sz%!tQ%>fS1Cg00?kS1Df>f=f<f;f:f9O6f0O2!vA%AIS1E!vV&!s-$0g00BJS1FQ1CQ1>Q1E!tz&!sY$FQ1Cf3f1O2Q1C!s?$2O2S1GpB1000S1H!sI&2!sU%Cf1f0O2!s1$!ss&!t{%1O2S1I!s\'JQ1I!s_&4f!sT%!sN$2O2!sI%g00Bef2!st$3S1Kf1n20010!s#$12!s-%0i201xpB0120i212l2!s2$1i222l1!s2$2S1L!ua,!ui+Q1HpB1120!s+$1!s+$2S1Mf0Q1BQ13g00DIS1N!xW+DiS1Og00EFS1PQ1:f;O2S1Qg00F0S1RQ!yp4Q19!yk%!yo%S!s,%TO2Q1QO4!t4%Q!t/-FNS1Ug00FkS1Vf@O1Q!s|1g00H<S1W!s4$WQ!zq%S1X!t3,O1S1YO2Q1UQ!sh8!s`'W!s2'!sb$S1Z!si/!s9%[O2!tr7HaS1\!t-$\!t&1!s|+!s/+!tm&]!t&5^O2S1_O4S1`!t02Q!uw$J7S1af@!{o$KPS1bO2S1c!tD$cg00L^S1d!tm9MmS1e!uo%UQ!s0%g00OFS1f!t}$!~;$gf?O2O2O4g00OcS1hQ13O1S1i!|[%O3O3S1j!zy$3g00PCS1k!sz%!s8&QZS1lf@f<O2!s:+S2S1m!}T$!s4$OS1nf>!t1$TeS1of=O1!t%'p!|R$4!{c%Q1j!{d&Q1p!{e%!s?'!v82OQ!z5%<O2S1qQ!y_%q!u|4!xk&AO1Q!xz-!s5$!xB0!wA6Q1a!sO%!w7$r!s8$rQ!w28Q1e!sQ%U!s0+fQ1gf@!vx%Q!vk/f3!~j,3Q1k!sU%!s3%lfAf=!ve'Q!v`'Q1nf?O4Q1of>!vV'!sl&g00V?S1sfB!#50&f8f=O7f4O2f0!vV?>O2S1t!vV&t!vV;C!vV1C!vVKC!vV+u!s8$u!vV=C!vV+C!vV+B!vV75!vV2D!vV/Df@!vV8B!vV%A!vV+6O2Q1LQ!#50$kfF!sk/FfB!sk8D!sk%C!sk%S1vf8!zq/!sl$f8!tm&vf8!zu/kfGO1f9!u20lfGfC!t88E!t8%D!t8%!s]+sfHfBfAf@f?f>fCO7f:!xN+kfIO1f;!t/2JfF!t/8H!t/%G!t/&<!v+/lfLfHO2S1w!s_6J!s_%IO1O3S1xf>!ux/wf>!tN&xf>!ut/lfMfIO2f?!tm0!s}-K!s}%JO1O3!sL+sfNfHfGfFfEfDfIO7f@!ue+lfOfKO2fA!sx;N!sx%M!sx$B!uV/!sK-PO4S1yQ1ofOO1fD!uB/yfD!t%&!sC&!uF/!si-QO4fE!sP+PO1!s4+sfTfNfMfLfKfJfOO7fF!u5+!sg-SO4fG!sg+SO1fHO2g00WU!sJ$nfUQ1=fOfNfMO3S1zfIf1fKO7!sW$nQ1zO1fIO2!#=c7FQ1HQ1JQ1G!vC'Ef4f3O3f!#?7'Q1Kf0!#?&6!#>}$!#>w$!#>q$!t18J!#>n4!#>k&!#3u5TO2S1{!~G$!#;n$Z!#;C$|g00Y=!#Ay$}Q1{!#3`A!#<X4!#<R-!#<K%S1~!#<N,20O2S2!#>:$7O1S22O2S23Q1UQ!s<&8O1S24O2S25!#4P7Y!#4P'Y!#4P&Q1<fSO!#D%$26!#6<:!sU$!t{8~!#>C127O2S28!s^/[O2S29!t%4fQQ1UfQfPO2S2:O!#>45ZUS2;fQ!u'%!s0%g00[\S2<fPO1O2S2=!#6Z1O3O3S2>Q1o!yB$2Q1?fSO1Q1@!s3$A!t3$2Q1=fQfPfOO3fR!s['?O1S2@fKg00\dS2AQ1CQ2>fKO2S2B!s3$@fK!{>$]?Q10fX!z^%g00]]S2C!s1%^6S2D!yC,UO2S2E!v'$|!v_$SO1S2FO2S2GO2fL!su$^RS2HfLQ2EO2O2O1S2IQ1FQ!sy$Q2DQ1\fLO2Q!sJ$1_!sJ'J!sJ023!sJ,25!sJ'K!sn1efZO1fLO2S2L!su&U!s<&!#:M%0!s`$!sd$!sa1!x<$ZO1Q27!u-%!sf,!s>%1[!s_7fR!sR/fRfQ!t,82;fR!th%!s}+!s9%Q2<fQ!z\%O2!xl$^nS2M!s6%S2N!t}'i231z!~A$3!u-1OQ1{Q1TO2fK!t'%KQ1{O2S2O!uZ:!zp$Y!sV/29O2S2P!sV5\!sz-!w]+Q!sz4a!sz%bO2S2R!sY-UQ2R!#?3$!w66!}X$!z:%S!sV+!}n/fXO!wq,!v0'!#8,$!yU&!y7%!xq/!xc:Y!sp/!vq+fE!ve1!{6$VO2S2T!vo%M!u@%MQ2T!u87!vl$\!vl'N!sS%N!s>/!yH8Q1\!sS-_!t$:a!sh%!vr$U!t'02U!vr>\O1!tX1!s9$!u}&[O!vo<!uK1]!uK'O!sq%O!s>/!uK<!sS,!uK=]!uK+V!t'02V!uK>]O1!tX1!s9$!uK&\!uK6!sg1!xI'YO2S2WQ2GO2fP!su%PQ2W!uC9!sG+!uC823!sh-5!u+9^O1!sl-U!s9&!u+&]!u+-!wF5^!#45&!sf0!s>%!#459V!sR/fVfU!t,82;fV!te2!s9%Q2<fU!#45+!y5-!s$%f0!tr3_!y:'Q!ss%Q!s>/!y:<R!sS%R!y:?`!y:+X!sV-UQ2X!y:>`O1!sS0!s9%!w4&_!u?+!y:;\fS!sc%S!th?a!th+Y!sV-UQ2Y!th>aO1!sS0!s9%!th&`!th4!se1!zz']O2S2Z!zz%T!ss%TQ2Z!w'9!sG+!zz;!sh,!zz:bO1!sl-U!s9&!u&&a!u&-!vB3V!sN$!zz$!sf0!s>%!zz:Z!sR/fZ!#7U'!zz4Z!te2!s9%Q2<fY!zzK\fU!sg%U!xW?d!xW+[fV!sV%V!t?$[!xW>dO1!sS0!s9%!vS&c!t^+!xW9!tE$e!tE+\fW!sp%W!tE$\!tE>eO1!sS0!s9%!tE&d!tE2!sc1!yt'aO2S2]!yt%X!sq%XQ2]!t>7\!sG,!yt;!sh,!yt:fO1!sl-U!s9&!u$&e!u$-!v@3V!sN$!yt$!sf0!s>%!yt:^!sR/f^!#6y'!yt4^!te2!s9%Q2<f]!#5pMafg!x4+^fY!sv%Y!sv$^!x4>hO1fZ!sS%Z!v2&h!v2+g!t=+!x47efiO1f[!sc%[!sc&i!sc+h!sc0!sa1!xo'eO2S2_!xo%\!so%\Q2!|-8\!sG,!xo;!sh,!xo:jO1!sl-U!s9&!t~&i!t~-1!xo4j!xo'!sf0!s>%!xo:b!sR/fb!#4n'!xo4b!te2!s9%Q2<fa!xoKefkO1f]!sk%]!uR&k!uR+j!uR-!wR1fef_!s\%_Q1Ufefd!tt;eO1!sQ/!s9&Q2<fd!tt2!v]1!xZ'iO2S2`!xZ%`!sn%`Q2`!t;61\!sG,!xZ;!sh,!xZ:nO1!sl-U!s9&!v-&m!v--1!xZ4n!xZ'!sf0!s>%!xZ:f!sR/ff!#3T'!vd4f!te2!s9%Q2<fe!xZ?!#JQ+fgfa!sf%aQ1Ufgff!t9;hO1fb!sQ%b!t9&h!t9%g!ww?2;!~6$c!s`%c!s`&i!s`%h!s`0!vZ1!xW'mO2S2a!xW%d!sl%dQ2a!ts61\!sG,!xW;!sh,!xW:rO1!sl-U!s9&!xW&q!vb+!xW7r!xW'!sf0!s>%!xW:j!sR/fj!#3<'!wD4j!te2!s9%Q2<fi!~3J2;!~3$e!sk%e!sk&k!sk%j!wO12A!wO6pO2S2b!wO%g!sl%gQ2b!v,7\!sG,!#Sx+c!wR3!sk,!#XW'd!wU3uO1!sr-U!s9&!wU&t!u`+1S2e!wX6u!wX'!si0!s>%!wX,S2f!w[0m!sU/fmfl!sO,g!w^3m!tn2!s9%Q2<fl!vq,S2h!wa$S2iO2S2jO2S2kO2S2lO2S2mO2!#`R&hg00_JS2!~y$1Q2nO1g00`6!#_M$`TQ10f2O2f1g00a2Q10O1O4S2og00aPS2p!s8$g00anS2qg00bRS2r!s;'c=S2sg00c\S2tQ2tg00d<S2ug00d\S2vQ!sQ&Q2sQ!sG$Q!sB$e@S2w!sB;dS2x!sB:fHS2y!u/%g3S2z!s1&VS2{!ub$5O2S2|g00h9S2}!s9$TO2O3g00h\S2~Q!sN&!#zh%2S30O4g00iCS31O7Q!tG9Q!tB$Q30g00icS32Q2|O4Q31O7S33O7O6g00jJS34Q2tO1Q!um9Q!uh9!tBA!uY$Q!uI$jlS35!s4$!uO%|O2!s1&2FO2O3O3Q2~Q30!th&Q!th%O8g00kO!t1,uO2S36g00l1f0f2g00lcg00m=S37g00m]S38O2Q1;Q!s6$n=f!y5$Q38O3dg00ni!w;%oHf1O3O4S39i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#k\$7i284__x!$'i$8!zs'!#3+%f!x/%f1!{t%!$,Z%g00ofS3:!#lp&!sS'1!#3N$2!sS%!$-R%Q!sN'!s++127!s+$8f0fh!#46%qO2fJO3i297__arith!tz$9Q2AQ2cQ2mfA!s1$dQ2l!|g+Q!|b/Q2oQ!|;&Q2q!xA9!y-n|!x[1!zwBQ32Q!yS&|!yV'^!yK$!sf%O7O6Q!z}v!tB%!tH220O2O3S3;!s6'2O2!z{3!uFL!sl,4!uF2O8Q36Q39!zT%!zH%!z?%!z7%!z/5f0!z#+Q1Uf!vB&!yZ/!#8W,Uf1!u@$S3<!u8$!z5+Q1UQ3<!t^%!z>G\fBO3!z+-eQ2kf!s1%fQ2j!z+~!z+L!yQ3Y!ww^!sl,[!ww-S3=!zB~!z<07!u35!tK%!yGU!y<&Y!#4P,!s9&[!yO;f!#>{%!yD-f1!sV5!yC;VfvO1fF!yG0gQ2if5!s1$hQ2Mf1g010CO4!s$/i2:2_H!u8$:i2;3OCb!s3$;!#6R$!#|/'1012!#|8%i2<1!sX%<i2=3OCa!s3$=!sX=!t,'>3O1e!s3$>!sSB<i2?3O1d!s3$?!sSE@3O1c!s3$@!sSEA3O1!u\%A!sS+1!sS;B3O1!uW%B!sS'1!sS4!#{v%fNO6!#DG0}!#r9$!#s^+!#rh023!#sX,!#JB4!#rC%26!s@4DQ28!sa%!#t13fQ!sz-:!s`7;fQ!#sM$!sK&=!sK&!#IG2eQ2Beg010_Q2?fVfKfLf2O5O4O!{k%<!$+=%XfR!#|#$fNfSO7fJO2ei2C2OC!sM$Ci2D2O5!vb$Di2E2O4!s2$E!wp20!yy/F2OK!sd$F!t9%!sX$F!y_%!s^=!sXgi2G2O!#?j$G!x`+!t8K0g012KQ1sf=f7f6f5f4f3f8O7Q1D!$H,+f8O6!vB$H3INC!s_$Hi2I2IN!s2$Ii2J2NR!s2$Ji2K1n!s1$Ki2L2ms!s2$Li2M2m!{'%Mi2N2e!$FU$Ni2O2st!s2$Oi2P2sp!s2$Pi2Q2k!sb%Qi2R2h!s2%Ri2S2c!s2%Si2T4nre!s4%Ti2U1L!s1$Uo").
Qed.

(** the busy list after recycling, as membership *)
Lemma xrec_refl : forall X, xrec X [] X.
Proof. unfold xrec. intros X b. cbn. tauto. Qed.
Lemma xrec_trans : forall X R1 X1 R2 X2, xrec X R1 X1 -> xrec X1 R2 X2 -> xrec X (R1 ++ R2) X2.
Proof.
  unfold xrec. intros X R1 X1 R2 X2 H1 H2 b. specialize (H1 b). specialize (H2 b). rewrite in_app_iff. tauto.
Qed.
Lemma xrec_equiv : forall X R R' X', (forall a, In a R <-> In a R') -> xrec X R X' -> xrec X R' X'.
Proof.
  unfold xrec. intros X R R' X' E H b. specialize (H b). specialize (E (xb_class b, xb_slot b)). tauto.
Qed.

(** a quarantined entry stays the busy list's while its key is not recycled *)
Lemma qprim_ids_in : forall es e c n, In e es -> fst e = CPrim c n -> In (c, snd e) (qprim_ids es).
Proof.
  intros es e c n IN E. unfold qprim_ids. apply in_flat_map. exists e. split; [exact IN|]. rewrite E. left. reflexivity.
Qed.
Lemma qentry_ok_xrec : forall X R X' e, xrec X R X' -> qentry_ok X e ->
  (forall c n, fst e = CPrim c n -> ~ In (c, snd e) R) -> qentry_ok X' e.
Proof.
  intros X R X' [ch k] XR QE NI. destruct ch as [c n | mb ms n]; cbn in QE |- *; [| exact I].
  destruct QE as (b1 & ctx & IN). exists b1, ctx. apply (proj2 (XR _)). split; [exact IN|]. cbn. apply (NI c n eq_refl).
Qed.
Lemma qentries_after : forall X X1 ch kk tl, xrec X (qprim_ids [(ch, kk)]) X1 ->
  List.NoDup (qprim_ids ((ch, kk) :: tl)) -> Forall (qentry_ok X) tl -> Forall (qentry_ok X1) tl.
Proof.
  intros X X1 ch kk tl XR ND QOK. rewrite Forall_forall in QOK |- *. intros e IN.
  apply (qentry_ok_xrec X _ X1 e XR (QOK e IN)). intros c n E INR.
  destruct ch as [c0 n0 | mb ms n0]; cbn in INR, ND; [| exact INR].
  destruct INR as [EQ | []]. apply NoDup_cons_iff in ND. destruct ND as [ND _]. apply ND. rewrite EQ.
  exact (qprim_ids_in tl e c n IN E).
Qed.
Lemma filter_cons_incl : forall ch l a, In a (List.filter is_sec l) -> In a (List.filter is_sec (ch :: l)).
Proof. intros ch l a H. cbn [List.filter]. destruct (is_sec ch); [right|]; exact H. Qed.
Lemma qprim_ids_cons : forall e tl a, In a (qprim_ids (e :: tl)) <-> In a (qprim_ids [e] ++ qprim_ids tl).
Proof. intros e tl a. unfold qprim_ids. cbn [flat_map]. rewrite app_nil_r. tauto. Qed.

Lemma qprim_ids_rev : forall l, qprim_ids (rev l) = rev (qprim_ids l).
Proof.
  induction l as [|[ch k] l IH]; [reflexivity|]. cbn [rev]. unfold qprim_ids in *. rewrite flat_map_app, IH.
  cbn [flat_map]. rewrite rev_app_distr. destruct ch; cbn [fst snd rev app]; reflexivity.
Qed.

(** DREC depends on its pending list only through the secondary chunks in it, as a multiset *)
Lemma filter_perm : forall (f : achunk -> bool) l l', Permutation l l' ->
  Permutation (List.filter f l) (List.filter f l').
Proof.
  intros f l l' P. induction P as [| x l l' P IH | x y l | l l' l'' P1 IH1 P2 IH2]; cbn [List.filter].
  - constructor.
  - destruct (f x); [apply perm_skip|]; exact IH.
  - destruct (f x), (f y); try apply perm_swap; apply Permutation_refl.
  - eapply perm_trans; eassumption.
Qed.
Lemma ASECc_perm : forall cs cs' L st X m, Permutation cs cs' -> ASECc cs L st X m -> ASECc cs' L st X m.
Proof.
  intros cs cs' L st X m P (WF & AR & AI & AP & AZ).
  destruct WF as (W1 & W2 & W3 & W4 & W5 & W6 & W7).
  refine (conj (conj W1 (conj W2 (conj W3 (conj _ (conj W5 (conj _ _)))))) (conj _ (conj AI (conj AP _)))).
  - rewrite <- (Permutation_length P). exact W4.
  - rewrite Forall_forall in W6 |- *. intros c IN. apply W6. eapply Permutation_in; [apply Permutation_sym; exact P| exact IN].
  - eapply sec_disjoint_perm; [exact P| exact W7].
  - destruct AR as (order & PO & AR). exists order. split; [eapply perm_trans; [exact PO| exact P]| exact AR].
  - unfold ashz in AZ |- *. intros x XR XH XC. apply AZ; [exact XR| exact XH|].
    rewrite Forall_forall in XC |- *. intros c IN. apply XC. eapply Permutation_in; [exact P| exact IN].
Qed.
Lemma DREC_perm : forall H RNG L st X ex ex' m, Permutation ex ex' -> DREC H RNG L st X ex m -> DREC H RNG L st X ex' m.
Proof.
  intros H RNG L st X ex ex' m P (AR & AS & AN & RS & CI). split; [exact AR|].
  split; [| split; [exact AN| split; [| exact CI]]].
  - eapply ASECc_perm; [| exact AS]. apply Permutation_app_head. apply filter_perm. exact P.
  - unfold RSEC in *. rewrite Forall_forall in RS |- *. intros c IN. apply RS.
    eapply Permutation_in; [apply Permutation_sym, filter_perm; exact P| exact IN].
Qed.

(** the tmp cache's batches across writes that miss their slots *)
Lemma abatch_cells_munch : forall L W m m' b q nx, abatch_cells L m b q nx -> munch W m m' ->
  disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES -> abatch_cells L m' b q nx.
Proof.
  intros L W m m' b q nx (BH & BU & BJ & BN & BK & BQ) MU D. unfold Q_BATCH_BYTES, Q_BATCH in *.
  refine (conj _ (conj _ (conj _ (conj BN (conj BK BQ))))).
  - eapply rw_cells_munch; [exact BH| exact MU|]. cbn [cells_size csize Nat.add].
    eapply disjoint_from_sub; [exact D| lia| lia| lia].
  - eapply u64arr_munch; [exact BU| exact MU|]. rewrite length_map.
    rewrite (qhdrs_rev L _ _ (eq_sym BK)), length_map, length_rev, length_combine, BK, Nat.min_id.
    eapply disjoint_from_sub; [exact D| lia| lia| lia].
  - eapply junk_munch; [exact BJ| exact MU| unfold Q_BATCH_BYTES; lia|].
    eapply disjoint_from_sub; [exact D| lia| unfold Q_BATCH_BYTES; lia| unfold Q_BATCH_BYTES; lia].
Qed.
Lemma abatches_to_munch : forall L W m m' bs qs nx, abatches_to L m bs qs nx -> munch W m m' ->
  Forall (fun q => disjoint_from W (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs -> abatches_to L m' bs qs nx.
Proof.
  intros L W m m'. induction bs as [|b bs IH]; intros [|q qs] nx AB MU D; cbn in AB |- *; try exact AB.
  destruct AB as (AC & AB). inversion D as [|? ? D1 D2]. split; [eapply abatch_cells_munch; eassumption|].
  eapply IH; eassumption.
Qed.

Lemma nodup_app_disj : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [|a l1 IH]; intros l2 x ND I1 I2; [destruct I1|].
  cbn [app] in ND. apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
  destruct I1 as [<- | I1]; [apply N1; apply in_app_iff; right; exact I2| exact (IH l2 x N2 I1 I2)].
Qed.

(** the tmp cache's other batches stay the representation's after one batch is recycled *)
Lemma rbatches_ok_tail : forall X X' b q bs qs,
  rbatches_ok X (b :: bs) (q :: qs) -> List.NoDup (qprim_ids (qentries (b :: bs) (q :: qs))) ->
  Forall (fun q0 => ~ In (K_BATCH_CLASS, qb_slot q0) (qprim_ids (qentries (b :: bs) (q :: qs)))) (q :: qs) ->
  xrec X (qprim_ids (combine (b_chunks b) (qb_ks q)) ++ [(K_BATCH_CLASS, qb_slot q)]) X' ->
  rbatches_ok X' bs qs.
Proof.
  intros X X' b q bs qs (QOK & NDS & POS & BB) ND NBK XR. cbn [qentries] in QOK, ND, NBK.
  unfold qprim_ids in ND. rewrite flat_map_app in ND. fold (qprim_ids (combine (b_chunks b) (qb_ks q))) in ND.
  fold (qprim_ids (qentries bs qs)) in ND.
  apply Forall_app in QOK. destruct QOK as (_ & QOK).
  inversion NDS as [|? ? NIN NDS']. inversion POS as [|? ? _ POS']. inversion BB as [|? ? _ BB'].
  refine (conj _ (conj NDS' (conj POS' _))).
  - rewrite Forall_forall in QOK |- *. intros e IN. apply (qentry_ok_xrec X _ X' e XR (QOK e IN)).
    intros c n E INR. apply in_app_iff in INR. destruct INR as [INR | [INR | []]].
    + exact (nodup_app_disj _ _ _ ND INR (qprim_ids_in _ e c n IN E)).
    + inversion NBK as [|? ? NB0 _]. apply NB0. rewrite INR. unfold qprim_ids. rewrite flat_map_app.
      apply in_app_iff. right. exact (qprim_ids_in _ e c n IN E).
  - rewrite Forall_forall in BB' |- *. intros q0 IN0. destruct (BB' q0 IN0) as (bb & INB & BS & BC & BSL).
    exists bb. split; [| exact (conj BS (conj BC BSL))]. apply (proj2 (XR bb)). split; [exact INB|].
    rewrite BC, BSL. intros INR. apply in_app_iff in INR. destruct INR as [INR | [INR | []]].
    + rewrite Forall_forall in NBK. apply (NBK q0 (or_intror IN0)). unfold qprim_ids. rewrite flat_map_app.
      apply in_app_iff. left. exact INR.
    + injection INR as E. apply NIN. rewrite E. apply in_map. exact IN0.
Qed.

(** the recycle steps keep the chunk lists and the reserve count *)
Lemma recycle_chunk_st_keep : forall st ch,
  sec_chunks_of (AsanCtrlSt.recycle_chunk_st st ch) = sec_chunks_of st
  /\ a_nres (AsanCtrlSt.recycle_chunk_st st ch) = a_nres st.
Proof.
  intros st ch. destruct ch as [c n | mb ms n]; cbn [AsanCtrlSt.recycle_chunk_st].
  - unfold AsanCtrlSt.cache_dealloc_st, AsanCtrlSt.ensure_st, init_cache, put_cls, set_cls. cbv zeta.
    destruct (a_cinit st) eqn:EC; cbn [negb];
      repeat match goal with |- context [if ?b then _ else _] => destruct b end;
      (split; [apply sec_chunks_of_eq; reflexivity| reflexivity]).
  - unfold AsanCtrlSt.large_dealloc_st. split; [apply sec_chunks_of_eq; reflexivity| reflexivity].
Qed.

Lemma recycle_chunks_st_keep : forall l st,
  sec_chunks_of (AsanCtrlSt.recycle_chunks_st st l) = sec_chunks_of st
  /\ a_nres (AsanCtrlSt.recycle_chunks_st st l) = a_nres st.
Proof.
  induction l as [|ch l IH]; intros st; [split; reflexivity|]. cbn [AsanCtrlSt.recycle_chunks_st].
  destruct (IH (AsanCtrlSt.recycle_chunk_st st ch)) as (E1 & E2). destruct (recycle_chunk_st_keep st ch) as (F1 & F2).
  split; congruence.
Qed.
Lemma batch_st_keep : forall st b,
  sec_chunks_of (AsanCtrlSt.cache_dealloc_st (AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b))) K_BATCH_CLASS)
    = sec_chunks_of st
  /\ a_nres (AsanCtrlSt.cache_dealloc_st (AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b))) K_BATCH_CLASS) = a_nres st.
Proof.
  intros st b. destruct (recycle_chunks_st_keep (rev (b_chunks b)) st) as (E1 & E2).
  destruct (recycle_chunk_st_keep (AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b))) (CPrim K_BATCH_CLASS 0))
    as (F1 & F2).
  cbn [AsanCtrlSt.recycle_chunk_st] in F1, F2. split; congruence.
Qed.
Lemma sec_chunks_of_qplus : forall st bs,
  sec_chunks_of (qplus st bs) = sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs).
Proof.
  intros st bs. unfold sec_chunks_of, achunks, qplus, set_qglob. cbn [a_live a_qloc a_qglob].
  rewrite !flat_map_app, !List.filter_app, <- !app_assoc. reflexivity.
Qed.
(** disjointness by pieces *)
Lemma disjoint_from_app : forall l1 l2 A n, disjoint_from l1 A n -> disjoint_from l2 A n -> disjoint_from (l1 ++ l2) A n.
Proof.
  induction l1 as [|[lo hi] l1 IH]; intros l2 A n D1 D2; cbn in *; [exact D2|]. destruct D1 as [D0 D1].
  split; [exact D0| apply IH; assumption].
Qed.
Lemma disjoint_from_flat_map : forall {X} (f : X -> list (Z * Z)) l A n,
  (forall a, In a l -> disjoint_from (f a) A n) -> disjoint_from (flat_map f l) A n.
Proof.
  intros X f. induction l as [|a l IH]; intros A n H; cbn [flat_map]; [exact I|].
  apply disjoint_from_app; [apply H; left; reflexivity| apply IH; intros b Hb; apply H; right; exact Hb].
Qed.
(** a busy entry's slot lies in its class's mapped user area, below the free array *)
Lemma busy_slot_ok : forall L st X b, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ARep.awf L st X -> In b (x_busy X) ->
  1 <= xb_class b < K_NUM_CLASSES /\ 0 <= xb_slot b
  /\ (xb_slot b + 1) * size_of_class (xb_class b) <= c_mapped_user (get_cls st (xb_class b))
  /\ c_mapped_user (get_cls st (xb_class b)) <= K_FREEARR_OFF.
Proof.
  intros L st X b AWF IN. destruct AWF as (_ & _ & _ & _ & _ & W6 & _ & W8 & _).
  destruct (W8 b IN) as (HC & _).
  destruct (W6 (xb_class b) HC) as (A1 & (A2 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & KR).
  assert (INS : In (xb_slot b) (busy_slots X (xb_class b))).
  { unfold busy_slots. apply in_map. apply filter_In. split; [exact IN| apply Z.eqb_refl]. }
  specialize (KR (xb_slot b) ltac:(apply in_app_iff; right; apply in_app_iff; right; exact INS)).
  pose proof (size_of_class_facts _ HC) as (S1 & _). unfold ndist in KR.
  pose proof (Z.mul_div_le (c_allocated_user (get_cls st (xb_class b))) (size_of_class (xb_class b)) ltac:(lia)) as MD.
  split; [exact HC|]. split; [lia|]. split; [| exact A2]. nia.
Qed.
(** two distinct entries of a list cannot share an image if the image list has no duplicate *)
Lemma nodup_map_inj : forall {A B} (f : A -> B) l x y, List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A B f l. induction l as [|a l IH]; intros x y ND IX IY E; [destruct IX|]. cbn [map] in ND.
  apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
  destruct IX as [<- | IX], IY as [<- | IY]; [reflexivity| | | exact (IH x y N2 IX IY E)].
  - exfalso. apply N1. rewrite E. apply in_map. exact IY.
  - exfalso. apply N1. rewrite <- E. apply in_map. exact IX.
Qed.

(** the end: DREC with nothing pending is AREP with ASec's hole back on *)
Lemma arep_hq_of_drec : forall H RNG L st X m,
  (forall L0 st0 X0 m0, ah_sec H L0 st0 X0 m0 <-> ASEC_of L0 st0 X0 m0) ->
  DREC H RNG L st X [] m -> AREP (hq_off H) L st X m.
Proof.
  intros H RNG L st X m HS (AR & AS & _). cbn [List.filter] in AS. rewrite app_nil_r in AS.
  destruct AR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  refine (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj _ (conj A8 (conj A9 (conj A10 (conj A11 A12))))))))))).
  cbn [ah_sec hq_off]. apply HS. exact AS.
Qed.
(** DoRecycle's footprint (its frame below, the calls', the tmp cache) inside the continuation's *)
Lemma drec_recy_sub : forall L st bs qs (sp : word) T, 4208 <= bv_unsigned sp ->
  sub_fp ((T, T + 32) :: drec_W L (a_nres st) (flat_map b_chunks bs)
                           (sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs)) (qprim_ids (qentries bs qs))
                           (Z_to_bv 64 (bv_unsigned sp - 112)))
         ((T, T + 32) :: recy_W L st bs qs sp DORC_STK).
Proof.
  intros L st bs qs sp T SP x OK. cbn [outside] in OK |- *. destruct OK as (O0 & OK). split; [exact O0|].
  unfold recy_W in OK. unfold drec_W.
  apply outside_app2 in OK. destruct OK as (O1 & OK). apply outside_app2 in OK. destruct OK as (O2 & OK).
  apply outside_app2 in OK. destruct OK as (O3 & OK). apply outside_app2 in OK. destruct OK as (_ & OK).
  apply outside_app2 in OK. destruct OK as (O5 & O6).
  apply outside_app2. split; [| apply outside_app2; split; [exact O2| apply outside_app2; split; [exact O3|
    apply outside_app2; split; [exact O5|]]]].
  - pose proof (bv_unsigned_in_range _ sp) as SR. unfold bv_modulus in SR.
    rewrite unsigned_lit by lia. cbn [outside] in O1 |- *. unfold DORC_STK in O1. tauto || (intuition lia).
  - eapply outside_sec_hdr_incl; [| exact O6]. intros a IA. apply in_app_iff in IA. apply in_app_iff.
    destruct IA as [IA | IA].
    + left. unfold sec_chunks_of in IA. apply filter_In in IA. exact (proj1 IA).
    + right. apply filter_In in IA. exact (proj1 IA).
Qed.
Lemma abatches_to_length : forall L m bs qs nx, abatches_to L m bs qs nx -> length bs = length qs.
Proof.
  intros L m. induction bs as [|b bs IH]; intros [|q qs] nx H; cbn in H |- *; try contradiction; [reflexivity|].
  f_equal. eapply IH. exact (proj2 H).
Qed.
Lemma slots_length : forall qs, List.NoDup (map qb_slot qs) ->
  Forall (fun q => 0 <= qb_slot q /\ qb_slot q < 458752) qs -> Z.of_nat (length qs) <= 458752.
Proof.
  intros qs ND FA.
  assert (LE : (length (map qb_slot qs) <= length (map Z.of_nat (List.seq 0 (Z.to_nat 458752))))%nat).
  { apply NoDup_incl_length; [exact ND|]. intros s IN. apply in_map_iff in IN. destruct IN as (q & <- & IN).
    rewrite Forall_forall in FA. destruct (FA q IN) as (F1 & F2). apply in_map_iff. exists (Z.to_nat (qb_slot q)).
    split; [lia|]. apply in_seq. lia. }
  rewrite !length_map, length_seq in LE. lia.
Qed.
Lemma wsub : forall x y : Z, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) - bv_unsigned (Z_to_bv 64 y)) = Z_to_bv 64 (x - y).
Proof.
  intros x y. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. rewrite (Zminus_mod x y). reflexivity.
Qed.

(* r1: a range at or above ATOP's shadow (the stack, the tmp cache, the primary space) crosses AFpZone.fpk *)
Local Ltac zhi := first [ apply AFpZone.zapart_atop; lia
                        | apply AFpZone.zapart_hi; pose proof (@AFpZone.shad_atop_lt rc) as [? ?]; lia ].

Section W4.
  Hypothesis HIF : drec_hiframeA.
  Hypothesis PRIM : prim_stepA.
  Hypothesis BATCH : batch_stepA.
  Hypothesis SEC : sec_stepA.

  (** the chunk loop, [a1115] .. [a1115]: entries j .. n - 1 of the batch at B ([es], in array order), each through
      QuarantineCallback::Recycle (W5p or W5s); out at [a1115] *)
  Lemma inner_loopA : forall (es : list (achunk * Z)) RNG {R} (K' : astate -> AM R)
      (Q : R -> footprint -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
      (ex cs hs : list achunk) (ks : list (Z * Z)) (B j n nres lo : Z),
    s7 = Z_to_bv 64 (B + 152 + 8 * j) -> s8 = Z_to_bv 64 (n + 16) -> s9 = Z_to_bv 64 (16 + j) ->
    0 <= j -> j + Z.of_nat (length es) = n -> es <> [] -> n <= Q_BATCH -> 0 <= B -> 0x10007fff8000 <= B ->
    B + Q_BATCH_BYTES < 2^64 ->
    u64arr asegs m (B + 24 + 8 * j) (map (fun e => Z_to_bv 64 (qhdr L (fst e) (snd e))) es) ->
    rng RNG (B + 24 + 8 * j) (8 * Z.of_nat (length es)) ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 4096 -> mem_inv asegs m ->
    tp = Z_to_bv 64 ATP ->
    rw_cells asegs m (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    rng RNG lo (bv_unsigned sp + 16 - lo) ->
    DREC H RNG L st X (map fst es ++ ex) m -> ahole_laws H -> adepot_mframe H ->
    Forall (qentry_ok X) es -> List.NoDup (qprim_ids es) ->
    incl (map fst es) cs -> incl (qprim_ids es) ks -> incl (sec_chunks_of st ++ List.filter is_sec (map fst es ++ ex)) hs ->
    a_nres st = nres ->
    disjoint_from (drec_W L nres cs hs ks sp) (bv_unsigned sp + 8) 8 ->
    disjoint_from (drec_W L nres cs hs ks sp) (B + 24 + 8 * j) (8 * Z.of_nat (length es)) ->
    (forall st' X' RNG' m' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.recycle_chunks_st st (map fst es) -> xrec X (qprim_ids es) X' ->
        DREC H RNG' L st' X' ex m' -> munch (drec_W L nres cs hs ks sp) m m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (K' st')) (epostF Q)
          (MS (mkR ra' sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6
                   (Z_to_bv 64 (B + 152 + 8 * n)) s8 (Z_to_bv 64 (16 + n)) s10 s11 t3' t4' t5' t6')
              F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xd0))) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunks st (map fst es) K')) (epostF Q)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xb8))) fc None m (seg_rom asegs)).
  Proof.
    induction es as [|e es IH]; intros until lo;
      intros E7 E8 E9 J0 JN NE NQ B0 BHI B1 UE RUE ST CEIL LO MI TP CBC RSTK DR HL HDM QOK NDK INC INK INH NR DSC DSE KONT;
      [contradiction|].
    destruct e as [ch kk]. cbn [map fst snd length] in *.
    subst s7 s8 s9 tp.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI. word_range sp SPR.
    iprefix.
    aload UE 0 (B + 24 + 8 * j).                 (* ld a1,-128(s7): the entry *)
    step.                                        (* add a0,sp,8 *)
    step.                                        (* jal QuarantineCallback::Recycle *)
    apply evtF_done. cbn [recycle_chunks].
    pose proof (recycle_chunk_st_keep st ch) as (KSC & KNR).
    (* back at [a1115] from either W5: the loop's step, then around (IH) or out *)
    assert (KA : forall st1 X1 RNG1 m1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' W1,
        AFpZone.fpk L RNG RNG1 -> st1 = AsanCtrlSt.recycle_chunk_st st ch -> xrec X (qprim_ids [(ch, kk)]) X1 ->
        DREC H RNG1 L st1 X1 (map fst es ++ ex) m1 -> munch W1 m m1 -> sub_fp W1 (drec_W L nres cs hs ks sp) ->
        mem_inv asegs m1 -> stk asegs m1 lo (bv_unsigned sp) ->
        implS asegs RNG1 (aembed ATOP (recycle_chunks st1 (map fst es) K')) (epostF Q)
          (MS (mkR (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xc4))) sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3
                   s4 s5 s6 (Z_to_bv 64 (B + 152 + 8 * j)) (Z_to_bv 64 (n + 16)) (Z_to_bv 64 (16 + j)) s10 s11
                   t3' t4' t5' t6')
              F (ret_pc (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xc4)))) fc None m1 (seg_rom asegs))).
    { intros st1 X1 RNG1 m1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' W1
        FP1 EST1 XR1 DR1 MU1 SUB1 MI1 ST1.
      apply (munch_weaken _ _ _ _ SUB1) in MU1. clear SUB1.
      assert (UE1 : u64arr asegs m1 (B + 24 + 8 * (j + 1)) (map (fun e => Z_to_bv 64 (qhdr L (fst e) (snd e))) es)).
      { replace (B + 24 + 8 * (j + 1)) with (B + 24 + 8 * j + 8) by lia.
        eapply u64arr_munch; [apply u64arr_tl in UE; exact UE| exact MU1|]. rewrite length_map.
        eapply disjoint_from_sub; [exact DSE| lia| rewrite Nat2Z.inj_succ in *; lia| lia]. }
      assert (CB1 : rw_cells asegs m1 (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))])
        by (eapply rw_cells_munch; [exact CBC| exact MU1| exact DSC]).
      replace (ret_pc (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xc4)))) with (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xc4))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      iprefix.
      step.                                      (* add s9,s9,1 *)
      step.                                      (* add s7,s7,8 *)
      step. if_cases K0; zify_cond K0.           (* bne s9,s8 *)
      - (* around: the next entry *)
        destruct es as [|e' es']; [cbn [length] in JN; exfalso; lia|].
        apply evtF_done.
        eapply IH with (j := j + 1) (m := m1) (st := st1) (X := X1) (RNG := RNG1) (B := B) (n := n) (nres := nres)
          (lo := lo) (ex := ex) (cs := cs) (hs := hs) (ks := ks) (H := H) (L := L).
        + f_equal. lia.
        + reflexivity.
        + f_equal. lia.
        + lia.
        + cbn [length] in JN |- *. lia.
        + discriminate.
        + exact NQ.
        + exact B0.
        + exact BHI.
        + exact B1.
        + exact UE1.
        + eapply rng_sub'; [eapply AFpZone.rng_fpk; [exact FP1| exact RUE| zhi]|]. cbn [length]. lia.
        + exact ST1.
        + exact CEIL.
        + exact LO.
        + exact MI1.
        + reflexivity.
        + exact CB1.
        + eapply AFpZone.rng_fpk; [exact FP1| exact RSTK| zhi].
        + exact DR1.
        + exact HL.
        + exact HDM.
        + eapply qentries_after; [exact XR1| exact NDK| inversion QOK; assumption].
        + unfold qprim_ids in NDK |- *. cbn [flat_map] in NDK. apply NoDup_app_remove_l in NDK. exact NDK.
        + intros a IA. apply INC. right. exact IA.
        + intros a IA. apply INK. apply (proj2 (qprim_ids_cons _ _ a)). apply in_app_iff. right. exact IA.
        + intros a IA. apply INH. rewrite EST1, KSC in IA. apply in_app_iff in IA. apply in_app_iff.
          destruct IA as [IA | IA]; [left; exact IA| right; exact (filter_cons_incl ch _ a IA)].
        + rewrite EST1, KNR. exact NR.
        + exact DSC.
        + eapply disjoint_from_sub; [exact DSE| lia| cbn [length] in *; lia| lia].
        + intros st2 X2 RNG2 m2 ra2 u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 FP2 EST2 XR2 DR2 MU2 MI2 ST2.
          eapply KONT; [eapply AFpZone.fpk_trans; [exact FP1| exact FP2]| | | exact DR2| eapply munch_trans; [exact MU1| exact MU2]
                       | exact MI2| exact ST2].
          * rewrite EST2, EST1. reflexivity.
          * eapply xrec_equiv; [| exact (xrec_trans _ _ _ _ _ XR1 XR2)]. intros a. rewrite qprim_ids_cons. tauto.
      - (* out: that was the last entry *)
        unfold Q_BATCH in NQ. rewrite !Z.mod_small in K0 by lia.
        destruct es as [|e' es']; [| cbn [length] in JN; exfalso; lia].
        setreg 23 (Z_to_bv 64 (B + 152 + 8 * n)) ltac:(f_equal; cbn [length] in JN; lia).
        setreg 25 (Z_to_bv 64 (16 + n)) ltac:(f_equal; cbn [length] in JN; lia).
        apply evtF_done. cbn [map app] in *.
        eapply KONT; [exact FP1| rewrite EST1; reflexivity| exact XR1| exact DR1| exact MU1| exact MI1| exact ST1]. }
    destruct ch as [c n0 | mb ms n0].
    - (* a primary chunk: W5p *)
      change (DREC H RNG L st X (CPrim c n0 :: map fst es ++ ex) m) with (DREC H RNG L st X (map fst es ++ ex) m) in DR.
      assert (KC : 1 <= c < K_NUM_CLASSES).
      { inversion QOK as [|? ? Q0 _]. cbn in Q0. destruct Q0 as (b1 & ctx & IN).
        destruct DR as ((AWF & _) & _). destruct AWF as (_ & _ & _ & _ & _ & _ & _ & AWB & _).
        destruct (AWB _ IN) as (C & _). exact C. }
      eapply PRIM with (CBO := bv_unsigned sp + 8) (lo := lo) (kk := kk) (c := c) (n := n0) (ex := map fst es ++ ex)
        (H := H) (L := L) (st := st) (X := X);
        [lia| eapply rng_sub'; [exact RSTK| lia]| exact ST| exact CEIL| unfold QCR_STK, LCD_STK, RTA_STK; lia| exact MI
        | reflexivity| reflexivity| reflexivity| exact CBC| exact DR| exact HL| inversion QOK; assumption
        | eapply rng_sub'; [exact RSTK| lia]|].
      intros st1 X1 RNG1 m1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FP1 EST1 XR1 DR1 MU1 WM1 MI1 ST1.
      eapply KA; [exact (AFpZone.fpk_of_le _ _ _ FP1)| exact EST1| exact XR1| exact DR1| exact MU1| | exact MI1| exact ST1].
      apply pstep_sub; [exact KC| apply INK; unfold qprim_ids; cbn; left; reflexivity].
    - (* a secondary chunk: W5s; r1: its release is of its own shadow, in the zone (sec_wf1) *)
      assert (ZW : AFpZone.zone_W L [(shad mb, shad mb + shlen ms)]).
      { pose proof DR as (_ & (SWF & _) & _). pose proof SWF as (_ & _ & _ & _ & _ & SF1 & _).
        rewrite Forall_forall in SF1. apply AFpZone.zone_W_one. eapply AFpZoneS.sec_zone_of_wf1. apply SF1.
        apply in_or_app. right. cbn [List.filter is_sec]. left. reflexivity. }
      eapply SEC with (CBO := bv_unsigned sp + 8) (lo := lo) (kk := kk) (mb := mb) (ms := ms) (n := n0)
        (ex := map fst es ++ ex) (H := H) (L := L) (st := st) (X := X);
        [exact ST| exact CEIL| unfold LDA_STK; lia| exact MI| reflexivity| reflexivity| reflexivity
        | eexists; exact CBC| exact DR| exact HL| exact HDM| eapply rng_sub'; [exact RSTK| lia]|].
      intros st1 RNG1 m1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FP1 EST1 DR1 MU1 MI1 ST1.
      eapply KA; [exact (AFpZone.fpk_of_keep _ _ _ _ ZW FP1)| exact EST1| exact (xrec_refl X)| exact DR1| exact MU1| | exact MI1
                 | exact ST1].
      apply sstep_sub; [exact NR| apply INC; left; reflexivity| exact INH].
  Qed.

  (** one batch after its pop, [a1115] .. [a1115]: its entries (the chunk loop, when it has any), then
      LocalCache::Deallocate on the batch itself (W6; the batch is in the primary space, so the large path is not
      taken); back at [a1115] *)
  Lemma batch_midA : forall RNG {R} (K2 : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
      (b : abatch) (q : qbatchc) (ex cs hs : list achunk) (ks : list (Z * Z)) (nx nres lo : Z),
    let B := abatch_addr L (qb_slot q) in let es := combine (b_chunks b) (qb_ks q) in
    s1 = Z_to_bv 64 AINSTANCE -> s4 = Z_to_bv 64 B -> s5 = Z_to_bv 64 (2^37) ->
    abatch_cells L m b q nx -> rng RNG B Q_BATCH_BYTES ->
    0 <= qb_slot q -> (qb_slot q + 1) * Q_BATCH_BYTES <= K_FREEARR_OFF ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 4096 -> mem_inv asegs m ->
    tp = Z_to_bv 64 ATP ->
    rw_cells asegs m (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    rng RNG lo (bv_unsigned sp + 16 - lo) ->
    DREC H RNG L st X (b_chunks b ++ ex) m -> ahole_laws H -> adepot_mframe H ->
    Forall (qentry_ok X) es -> List.NoDup (qprim_ids es) ->
    (exists bb, In bb (x_busy X) /\ xb_st bb = BBatch /\ xb_class bb = K_BATCH_CLASS /\ xb_slot bb = qb_slot q) ->
    ~ In (K_BATCH_CLASS, qb_slot q) (qprim_ids es) ->
    incl (b_chunks b) cs -> incl (qprim_ids es) ks ->
    incl (sec_chunks_of st ++ List.filter is_sec (b_chunks b ++ ex)) hs -> a_nres st = nres ->
    disjoint_from (drec_W L nres cs hs ks sp) (bv_unsigned sp + 8) 8 ->
    disjoint_from (drec_W L nres cs hs ks sp) B Q_BATCH_BYTES ->
    (forall st' X' RNG' m' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' ->
        st' = AsanCtrlSt.cache_dealloc_st (AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b))) K_BATCH_CLASS ->
        xrec X (qprim_ids es ++ [(K_BATCH_CLASS, qb_slot q)]) X' ->
        DREC H RNG' L st' X' ex m' -> munch (drec_W L nres cs hs ks sp) m m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (K2 st')) (epostF Q)
          (MS (mkR ra' sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6' s7' s8' s9' s10 s11
                   t3' t4' t5' t6')
              F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xfc))) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunks st (rev (b_chunks b)) (fun st1 => cache_dealloc st1 K_BATCH_CLASS K2)))
      (epostF Q)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xa4))) fc None m (seg_rom asegs)).
  Proof.
    intros until lo. cbv zeta.
    intros E1 E4 E5 BC RB QS0 QS1 ST CEIL LO MI TP CBC RSTK DR HL HDM QOK NDK BUSY NBK INC INK INH NR DSC DSB KONT.
    subst s1 s4 s5 tp.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI. word_range sp SPR.
    destruct BC as (BH & BU & BJ & BN & BKL & BNQ).
    rewrite (qhdrs_rev L _ _ (eq_sym BKL)) in BU. rewrite map_map in BU.
    assert (S24 : size_of_class K_BATCH_CLASS = Q_BATCH_BYTES) by (vm_compute; reflexivity).
    pose proof DR as ((AWF & _) & _). destruct AWF as (_ & _ & SP3 & SP1 & SP2 & _).
    unfold KHIGH in SP1.   (*              r2 AHeapP states the space floor as LibA.Shadow.KHIGH (11-15: a numeral); lia needs it *)
    assert (BEQ : abatch_addr L (qb_slot q) = al_space_beg L + 24 * 2^32 + qb_slot q * 8192).
    { unfold abatch_addr, aslot_addr, aregion, K_REGION. rewrite S24. unfold K_BATCH_CLASS, Q_BATCH_BYTES. ring. }
    unfold K_FREEARR_OFF, Q_BATCH_BYTES, K_SPACE_SIZE, K_SPACE_EXTRA in *.
    (* KB: after the chunks, at [a1115]: the space check, then Deallocate on the batch *)
    assert (KB : forall st1 X1 RNG1 m1 ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG1 -> st1 = AsanCtrlSt.recycle_chunks_st st (rev (b_chunks b)) ->
        xrec X (qprim_ids (combine (b_chunks b) (qb_ks q))) X1 -> DREC H RNG1 L st1 X1 ex m1 ->
        munch (drec_W L nres cs hs ks sp) m m1 -> mem_inv asegs m1 -> stk asegs m1 lo (bv_unsigned sp) ->
        implS asegs RNG1 (aembed ATOP (cache_dealloc st1 K_BATCH_CLASS K2)) (epostF Q)
          (MS (mkR ra' sp gp (Z_to_bv 64 ATP) t0' t1' t2' s0 (Z_to_bv 64 AINSTANCE) a0' a1' a2' a3' a4' a5' a6' a7' s2 s3
                   (Z_to_bv 64 (abatch_addr L (qb_slot q))) (Z_to_bv 64 (2^37)) s6' s7' s8' s9' s10 s11 t3' t4' t5' t6')
              F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xd0))) fc None m1 (seg_rom asegs))).
    { intros st1 X1 RNG1 m1 ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s6' s7' s8' s9' t3' t4' t5' t6'
        FP1 EST1 XR1 DR1 MU1 MI1 ST1.
      pose proof DR1 as ((_ & _ & AIN & _) & _ & ARN & _). destruct AIN as (I32 & _). destruct ARN as (RIM & _).
      assert (CB1 : rw_cells asegs m1 (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))])
        by (eapply rw_cells_munch; [exact CBC| exact MU1| exact DSC]).
      assert (RSTK1 : rng RNG1 lo (bv_unsigned sp + 16 - lo)) by (eapply AFpZone.rng_fpk; [exact FP1| exact RSTK| zhi]).
      unfold AINSTANCE in *. norm_addr I32.
      iprefix.
      step.                                      (* ld a1,32(s1): the space's begin *)
      step. if_cases K0; zify_cond K0; [exfalso; rewrite BEQ in *; lia|].        (* bltu s4,a1 *)
      step.                                      (* add a0,a1,s5 *)
      step. if_cases K1; zify_cond K1; [exfalso; rewrite BEQ in *; lia|].        (* bgeu s4,a0 *)
      step.                                      (* ld a0,8(sp) *)
      step. step. step.                          (* sub a1,s4,a1; sll a1,a1,27; srl a2,a1,59: the class *)
      setreg 12 (Z_to_bv 64 K_BATCH_CLASS) ltac:(
        f_equal; unfold K_BATCH_CLASS;
        rewrite (unsigned_lit (abatch_addr L (qb_slot q))) by (rewrite BEQ; lia);
        rewrite (unsigned_lit (al_space_beg L)) by lia;
        replace (abatch_addr L (qb_slot q) - al_space_beg L) with (103079215104 + qb_slot q * 8192)
          by (rewrite BEQ; ring);
        rewrite (unsigned_lit (103079215104 + qb_slot q * 8192)) by lia;
        rewrite Z.shiftl_mul_pow2 by lia;
        replace ((103079215104 + qb_slot q * 8192) * 2 ^ 27) with (24 * 576460752303423488 + qb_slot q * 1099511627776)
          by ring;
        rewrite (unsigned_lit (24 * 576460752303423488 + qb_slot q * 1099511627776)) by lia;
        rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 59) with 576460752303423488;
        rewrite Z.div_add_l by lia; rewrite Z.div_small by lia; lia).
      step. step.                                (* mv a1,s1; mv a3,s4 *)
      step.                                      (* jal LocalCache::Deallocate *)
      apply evtF_done.
      eapply BATCH with (q := qb_slot q) (ex := ex) (H := H) (L := L) (st := st1) (X := X1) (lo := lo);
        [exact ST1| exact CEIL| unfold LCD_STK, RTA_STK; lia| exact MI1| reflexivity| reflexivity| reflexivity
        | reflexivity| reflexivity| exact DR1| exact HL| | eapply rng_sub'; [exact RSTK1| lia]|].
      { destruct BUSY as (bb & IN & BS & BCL & BSL). exists bb.
        split; [| split; [exact BS| split; [exact BCL| exact BSL]]].
        apply (proj2 (XR1 bb)). split; [exact IN|]. rewrite BCL, BSL. exact NBK. }
      intros st2 X2 RNG2 m2 u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 FP2 EST2 XR2 DR2 MU2 WM2 MI2 ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xfc)))) with (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xfc))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply KONT; [eapply AFpZone.fpk_le_r; [exact FP1| exact FP2]| rewrite EST2, EST1; reflexivity
                   | exact (xrec_trans _ _ _ _ _ XR1 XR2)| exact DR2
                   | eapply munch_trans; [exact MU1| eapply munch_weaken; [apply bstep_sub| exact MU2]]
                   | exact MI2| exact ST2]. }
    iprefix.
    step.                                          (* ld s6,16(s4): the entry count *)
    step. if_cases K0; zify_cond K0.               (* beqz s6 *)
    - (* no entries: straight to the batch's own free *)
      unfold Q_BATCH in BNQ. rewrite Z.mod_small in K0 by lia.
      assert (CH0 : b_chunks b = []) by (apply length_zero_iff_nil; lia).
      apply evtF_done. rewrite CH0 in DR |- *. cbn [rev recycle_chunks].
      eapply KB; [exact (AFpZone.fpk_refl L RNG)| rewrite CH0; reflexivity| rewrite CH0; exact (xrec_refl X)| exact DR
                 | exact (munch_refl _ m)| exact MI| exact ST].
    - (* the entries: the chunk loop *)
      step. step. step.                            (* add s7,s4,152; add s8,s6,16; li s9,16 *)
      unfold Q_BATCH in BNQ.
      apply evtF_done.
      assert (LRC : length (rev (combine (b_chunks b) (qb_ks q))) = length (b_chunks b))
        by (rewrite length_rev, length_combine, BKL, Nat.min_id; reflexivity).
      rewrite <- (map_fst_rev_combine (b_chunks b) (qb_ks q)) by lia.
      eapply inner_loopA with (j := 0) (n := b_count b) (B := abatch_addr L (qb_slot q)) (ex := ex) (cs := cs) (hs := hs)
        (ks := ks) (nres := nres) (lo := lo) (H := H) (L := L) (st := st) (X := X) (RNG := RNG) (m := m).
      + f_equal; lia.
      + f_equal; rewrite ?unsigned_lit by lia; lia.
      + f_equal; lia.
      + lia.
      + rewrite LRC. lia.
      + intros E. apply (f_equal (@length _)) in E. rewrite LRC in E. cbn [length] in E. lia.
      + unfold Q_BATCH. lia.
      + rewrite BEQ. lia.
      + rewrite BEQ. lia.
      + rewrite BEQ. unfold Q_BATCH_BYTES. lia.
      + replace (abatch_addr L (qb_slot q) + 24 + 8 * 0) with (abatch_addr L (qb_slot q) + 24) by lia. exact BU.
      + eapply rng_sub'; [exact RB|]. rewrite LRC. lia.
      + exact ST.
      + exact CEIL.
      + exact LO.
      + exact MI.
      + reflexivity.
      + exact CBC.
      + exact RSTK.
      + rewrite map_fst_rev_combine by lia. eapply DREC_perm; [| exact DR].
        apply Permutation_app_tail. apply Permutation_rev.
      + exact HL.
      + exact HDM.
      + apply Forall_rev. exact QOK.
      + rewrite qprim_ids_rev. apply List.NoDup_rev. exact NDK.
      + rewrite map_fst_rev_combine by lia. intros a IA. apply INC. apply (proj2 (in_rev _ _)). exact IA.
      + rewrite qprim_ids_rev. intros a IA. apply INK. apply (proj2 (in_rev _ _)). exact IA.
      + rewrite map_fst_rev_combine by lia. intros a IA. apply INH. apply in_app_iff in IA. apply in_app_iff.
        destruct IA as [IA | IA]; [left; exact IA| right]. apply filter_In in IA. apply filter_In.
        destruct IA as (IA & IS). split; [| exact IS]. apply in_app_iff in IA. apply in_app_iff.
        destruct IA as [IA | IA]; [left; apply (proj2 (in_rev _ _)); exact IA| right; exact IA].
      + exact NR.
      + exact DSC.
      + eapply disjoint_from_sub; [exact DSB| lia| rewrite LRC; lia| lia].
      + intros st1 X1 RNG1 m1 ra1 u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 FP1 EST1 XR1 DR1 MU1 MI1 ST1.
        eapply KB; [exact FP1| rewrite EST1, map_fst_rev_combine by lia; reflexivity| | exact DR1| exact MU1| exact MI1
                   | exact ST1].
        eapply xrec_equiv; [| exact XR1]. intros a. rewrite qprim_ids_rev. split; apply in_rev.
  Qed.

  (** the batch loop, [a1115] .. [a1115]: pop the tmp cache's head batch (head := next, tail := 0 when it empties,
      count - 1, size - the batch's size), recycle it (batch_midA), around while the count is not 0; out at [a1115] *)
  Lemma outer_loopA : forall (bs : list abatch) (qs : list qbatchc) RNG {R} (k : astate -> AM R)
      (Q : R -> footprint -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
      (cs hs : list achunk) (ks : list (Z * Z)) (T nres lo : Z),
    s0 = Z_to_bv 64 T -> s1 = Z_to_bv 64 AINSTANCE -> s5 = Z_to_bv 64 (2^37) ->
    a0 = Z_to_bv 64 (Z.of_nat (length bs)) -> bs <> [] ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 4096 -> mem_inv asegs m ->
    tp = Z_to_bv 64 ATP ->
    rw_cells asegs m (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    rng RNG lo (bv_unsigned sp + 16 - lo) ->
    aqcache L m T bs qs (batches_bytes bs) -> rng RNG T 32 -> ATOP <= T -> T + 32 <= 2^64 ->
    (T + 32 <= bv_unsigned sp - 4096 \/ bv_unsigned sp + 112 <= T) ->
    rbatches_ok X bs qs -> List.NoDup (qprim_ids (qentries bs qs)) ->
    Forall (fun q => ~ In (K_BATCH_CLASS, qb_slot q) (qprim_ids (qentries bs qs))) qs ->
    Forall (fun q => rng RNG (abatch_addr L (qb_slot q)) Q_BATCH_BYTES
                     /\ (qb_slot q + 1) * Q_BATCH_BYTES <= K_FREEARR_OFF) qs ->
    DREC H RNG L st X (flat_map b_chunks bs) m -> ahole_laws H -> adepot_mframe H ->
    incl (flat_map b_chunks bs) cs -> incl (qprim_ids (qentries bs qs)) ks ->
    incl (sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs)) hs -> a_nres st = nres ->
    disjoint_from (drec_W L nres cs hs ks sp) (bv_unsigned sp + 8) 8 ->
    disjoint_from (drec_W L nres cs hs ks sp) T 32 ->
    Forall (fun q => disjoint_from (drec_W L nres cs hs ks sp) (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs ->
    Forall (fun q => T + 32 <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= T) qs ->
    (forall st' X' RNG' m' ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' s4' s6' s7' s8' s9' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.do_recycle_st st bs ->
        xrec X (qprim_ids (qentries bs qs) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) qs) X' ->
        DREC H RNG' L st' X' [] m' ->
        rw_cells asegs m' T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
        munch ((T, T + 32) :: drec_W L nres cs hs ks sp) m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
          (MS (mkR ra' sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4' s5 s6' s7' s8' s9' s10 s11
                   t3' t4' t5' t6')
              F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0x104))) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (do_recycle st bs k)) (epostF Q)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0x78))) fc None m (seg_rom asegs)).
  Proof.
    induction bs as [|b bs IH]; intros qs RNG R k Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 F fc m H L st X cs hs ks T nres lo
      ES0 ES1 ES5 EA0 NE ST CEIL LO MI TP CBC RSTK AQ RT TA TB TSP RB NDK NBK RQS DR HL HDM INC INK INH NR DSC DST DSB TSEP
      KONT; [contradiction|].
    destruct qs as [|q qs]; [destruct AQ as (_ & []) |].
    assert (LBS : Z.of_nat (length (b :: bs)) <= 458752).
    { destruct AQ as (_ & AB0). rewrite (abatches_to_length _ _ _ _ _ AB0).
      pose proof RB as (_ & NDS0 & POS0 & _). apply slots_length; [exact NDS0|].
      rewrite Forall_forall in POS0, RQS |- *. intros q0 IN0. destruct (RQS q0 IN0) as (_ & B0). specialize (POS0 q0 IN0).
      unfold Q_BATCH_BYTES, K_FREEARR_OFF in B0. lia. }
    pose proof NDK as NDK0. pose proof NBK as NBK0.
    subst s0 s1 s5 a0 tp.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI. word_range sp SPR.
    destruct AQ as (TC & AB). cbn [abatches abatches_to] in AB. destruct AB as (BC & AB).
    inversion RQS as [|? ? (RBq & QSq) RQS']. inversion DSB as [|? ? DSBq DSB']. inversion TSEP as [|? ? TSq TSEP'].
    pose proof RB as (_ & _ & POS & _). inversion POS as [|? ? QS0 _].
    destruct BC as (BH & BU & BJ & BN & BKL & BNQ).
    assert (S24 : size_of_class K_BATCH_CLASS = Q_BATCH_BYTES) by (vm_compute; reflexivity).
    pose proof DR as ((AWF & _) & _). destruct AWF as (_ & _ & SP3 & SP1 & SP2 & _).
    unfold KHIGH in SP1.   (*              r2 AHeapP states the space floor as LibA.Shadow.KHIGH (11-15: a numeral); lia needs it *)
    assert (BEQ : abatch_addr L (qb_slot q) = al_space_beg L + 24 * 2^32 + qb_slot q * 8192).
    { unfold abatch_addr, aslot_addr, aregion, K_REGION. rewrite S24. unfold K_BATCH_CLASS, Q_BATCH_BYTES. ring. }
    unfold K_FREEARR_OFF, Q_BATCH_BYTES, Q_BATCH, K_SPACE_SIZE, K_SPACE_EXTRA in *.
    assert (BRG : 0 <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= ATOP) by (rewrite BEQ; lia).
    pose proof (munch_refl [(T, T + 32)] m) as MUT. pose proof (wmono_refl asegs m) as WMT.
    box DR. box BU. box BJ. box AB. box CBC.
    iprefix.
    step.                                          (* ld s4,8(s0): the head batch *)
    setreg 20 (Z_to_bv 64 (abatch_addr L (qb_slot q))) ltac:(reflexivity).
    step.                                          (* ld a1,0(s4): its next *)
    box BH.
    step.                                          (* sd a1,8(s0): head := next *)
    (* bnez a1: the tail := 0 when the cache empties; both ways meet at [a1115] *)
    match goal with |- evtF ?segs ?RN ?QQ (MS ?RR ?FF _ ?fcc ?rv _ ?ro) =>
      assert (KR : forall mm v3, v3 = Z_to_bv 64 (qlast L qs) ->
                rw_cells asegs mm T [C8 (Z_to_bv 64 (Z.of_nat (length (b :: bs)))); C8 (Z_to_bv 64 (hd 0 (qaddrs L qs)));
                                     C8 v3; C8 (Z_to_bv 64 (batches_bytes (b :: bs)))] ->
                munch [(T, T + 32)] m mm -> wmono asegs m mm -> mem_inv asegs mm -> stk asegs mm lo (bv_unsigned sp) ->
                evtF segs RN QQ (MS RR FF (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0x8c))) fcc rv mm ro))
    end.
    { intros mm v3 EV3 TC2 MU2 WM2 MI2 ST2. subst v3.
      step.                                        (* add a0,a0,-1 *)
      step.                                        (* sd a0,0(s0): the count - 1 *)
      unbox BH.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
        assert (BH2 : rw_cells asegs mc (abatch_addr L (qb_slot q))
                        [C8 (Z_to_bv 64 (hd 0 (qaddrs L qs))); C8 (Z_to_bv 64 (b_size b)); C8 (Z_to_bv 64 (b_count b))])
          by (eapply cells_frame; [exact BH| exact MU2| exact WM2|]; cbn [disjoint_from cells_size csize Nat.add]; lia) end.
      step.                                        (* ld a0,8(s4): the batch's size *)
      step.                                        (* ld a1,24(s0) *)
      step.                                        (* sub a1,a1,a0 *)
      step.                                        (* sd a1,24(s0): the size - the batch's *)
      assert (LQH : length (qhdrs L (b_chunks b) (qb_ks q)) = length (b_chunks b))
        by (rewrite (qhdrs_rev L _ _ (eq_sym BKL)), length_map, length_rev, length_combine, BKL, Nat.min_id; reflexivity).
      unbox DR. unbox BU. unbox BJ. unbox AB. unbox CBC.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) => set (mc' := mc) end.
      assert (DR3 : DREC H RNG L st X (flat_map b_chunks (b :: bs)) mc').
      { eapply HIF; [exact DR| exact HL| exact MU2| exact WM2|]. apply Forall_cons; [cbn [fst]; lia| apply Forall_nil]. }
      assert (BU3 : u64arr asegs mc' (abatch_addr L (qb_slot q) + 24) (map (Z_to_bv 64) (qhdrs L (b_chunks b) (qb_ks q)))).
      { eapply u64arr_munch; [exact BU| exact MU2|]. rewrite length_map, LQH. cbn [disjoint_from]. lia. }
      assert (BJ3 : junk_at mc' (abatch_addr L (qb_slot q) + 24 + 8 * b_count b) (8192 - 24 - 8 * b_count b)).
      { eapply junk_munch; [exact BJ| exact MU2| lia|]. cbn [disjoint_from]. lia. }
      assert (AB3 : abatches_to L mc' bs qs 0).
      { eapply abatches_to_munch; [exact AB| exact MU2|]. eapply Forall_impl; [| exact TSEP'].
        intros q1 D1. cbv beta in D1 |- *. cbn [disjoint_from]. unfold Q_BATCH_BYTES in *. lia. }
      assert (CBC3 : rw_cells asegs mc' (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))]).
      { eapply rw_cells_munch; [exact CBC| exact MU2|]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
      subst mc'.
      clear DR BU BJ AB CBC.
      apply evtF_done. cbn [do_recycle].
      pose proof RB as (RBQ & _ & _ & RBB). cbn [qentries] in RBQ. apply Forall_app in RBQ. destruct RBQ as (RBQ1 & RBQ2).
      inversion RBB as [|? ? RBB1 RBB2].
      unfold qprim_ids in NDK, NBK, INK. cbn [qentries] in NDK, NBK, INK. rewrite flat_map_app in NDK, NBK, INK.
      fold (qprim_ids (combine (b_chunks b) (qb_ks q))) in NDK, NBK, INK.
      fold (qprim_ids (qentries bs qs)) in NDK, NBK, INK.
      inversion NBK as [|? ? NBK1 NBK2].
      eapply batch_midA with (K2 := fun st2 => do_recycle st2 bs k) (b := b) (q := q) (ex := flat_map b_chunks bs)
        (cs := cs) (hs := hs) (ks := ks) (nx := hd 0 (qaddrs L qs)) (nres := nres) (lo := lo) (H := H) (L := L)
        (st := st) (X := X) (RNG := RNG).
      all: try first [ reflexivity | exact QS0 | exact QSq | exact RBq | exact ST2 | exact CEIL | exact LO | exact MI2
                     | exact CBC3 | exact RSTK | exact DR3 | exact HL | exact HDM | exact RBQ1 | exact RBB1
                     | exact NR | exact DSC | exact DSBq | exact INH
                     | exact (conj BH2 (conj BU3 (conj BJ3 (conj BN (conj BKL BNQ)))))
                     | (apply NoDup_app_remove_r in NDK; exact NDK)
                     | (intros a IA; apply INC; cbn [flat_map]; apply in_app_iff; left; exact IA)
                     | (intros a IA; apply INK; apply in_app_iff; left; exact IA)
                     | (intros INq; apply NBK1; apply in_app_iff; left; exact INq) ].
      (* back at [a1115]: the count, then around or out *)
      intros st2 X2 RNG2 mB ra2 u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 w6 w7 w8 w9 u3 u4 u5 u6 FP2 EST2 XR2 DR2 MU3 MI3 ST3.
      lazymatch type of TC2 with rw_cells _ _ T ?cl =>
        assert (TC3 : rw_cells asegs mB T cl)
          by (eapply rw_cells_munch; [exact TC2| exact MU3| cbn [cells_size csize Nat.add]; exact DST]) end.
      assert (AB4 : abatches_to L mB bs qs 0) by (eapply abatches_to_munch; [exact AB3| exact MU3| exact DSB']).
      assert (CBC4 : rw_cells asegs mB (bv_unsigned sp + 8) [C8 (Z_to_bv 64 (acache_addr L 0))])
        by (eapply rw_cells_munch; [exact CBC3| exact MU3| exact DSC]).
      rewrite wsub in TC3. clear TC2.
      assert (MUA : munch ((T, T + 32) :: drec_W L nres cs hs ks sp) m mB).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]].
        - intros xq OK. cbn [outside] in OK |- *. tauto.
        - intros xq OK. cbn [outside] in OK. tauto. }
      pose proof (batch_st_keep st b) as (KSC & KNR). rewrite <- EST2 in KSC, KNR.
      assert (RT2 : rng RNG2 T 32) by (eapply AFpZone.rng_fpk; [exact FP2| exact RT| zhi]).
      (* r1: the remaining batches lie in the primary space, above ATOP's shadow *)
      assert (RQSP : Forall (fun q1 => (rng RNG (abatch_addr L (qb_slot q1)) 8192 /\ (qb_slot q1 + 1) * 8192 <= 0xE0000000)
                                       /\ 0 <= qb_slot q1) qs).
      { inversion POS as [|? ? _ POS']. rewrite Forall_forall in RQS', POS' |- *. intros q1 IN1.
        split; [exact (RQS' q1 IN1)| exact (POS' q1 IN1)]. }
      replace (ret_pc (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xfc)))) with (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0xfc))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      iprefix.
      step.                                      (* ld a0,0(s0): the count *)
      step. if_cases K2; zify_cond K2.           (* bnez a0 *)
      + (* another batch: around *)
        rewrite Z.mod_small in K2 by (cbn [length] in LBS |- *; lia).
        destruct bs as [|b' bs']; [cbn [length] in K2; exfalso; lia|].
        apply evtF_done.
        replace (Z.of_nat (length (b :: b' :: bs')) + -1) with (Z.of_nat (length (b' :: bs'))) in TC3
          by (cbn [length]; lia).
        replace (batches_bytes (b :: b' :: bs') - b_size b) with (batches_bytes (b' :: bs')) in TC3
          by (cbn [batches_bytes fold_right]; ring).
        eapply IH with (qs := qs) (RNG := RNG2) (st := st2) (X := X2) (cs := cs) (hs := hs) (ks := ks) (T := T)
          (nres := nres) (lo := lo) (H := H) (L := L) (k := k).
        all: try first [ reflexivity | exact ST3 | exact CEIL | exact LO | exact MI3 | exact CBC4 | exact TA | exact TB
                       | exact TSP | exact DR2 | exact HL | exact HDM | exact DSC | exact DST | exact DSB' | exact TSEP'
                       | (eapply AFpZone.rng_fpk; [exact FP2| exact RSTK| zhi]) | exact RT2
                       | exact (conj TC3 AB4) | discriminate
                       | (f_equal; cbn [length]; lia)
                       | (apply NoDup_app_remove_l in NDK; exact NDK)
                       | (eapply rbatches_ok_tail; [exact RB| exact NDK0| exact NBK0| exact XR2])
                       | (rewrite KNR; exact NR)
                       | (eapply Forall_impl; [| exact NBK2]; intros q1 NB1 IN1; apply NB1; apply in_app_iff; right;
                          exact IN1)
                       | (eapply Forall_impl; [| exact RQSP]; intros q1 ((R1 & B1) & P1); split; [| exact B1];
                          eapply AFpZone.rng_fpk; [exact FP2| exact R1|]; apply AFpZone.zapart_hi;
                          pose proof (@AFpZone.shad_atop_lt rc) as [? ?];
                          unfold abatch_addr, aslot_addr, aregion, K_REGION; rewrite S24; unfold K_BATCH_CLASS; lia)
                       | (intros a IA; apply INC; cbn [flat_map]; apply in_app_iff; right; exact IA)
                       | (intros a IA; apply INK; apply in_app_iff; right; exact IA)
                       | (intros a IA; apply INH; rewrite KSC in IA; apply in_app_iff in IA; apply in_app_iff;
                          destruct IA as [IA | IA]; [left; exact IA| right]; apply filter_In in IA; apply filter_In;
                          destruct IA as (IA & IS); split; [| exact IS]; cbn [flat_map]; apply in_app_iff; right;
                          exact IA) ].
        intros st3 X3 RNG3 mC. do 21 intro. intros FP3 EST3 XR3 DR3' TC5 MU4 MI4 ST4.
        eapply KONT; [eapply AFpZone.fpk_trans; [exact FP2| exact FP3]| rewrite EST3, EST2; reflexivity| | exact DR3'
                     | exact TC5| eapply munch_trans; [exact MUA| exact MU4]| exact MI4| exact ST4].
        eapply xrec_equiv; [| exact (xrec_trans _ _ _ _ _ XR2 XR3)].
        intros a. unfold qprim_ids. cbn [qentries map]. rewrite !flat_map_app, !in_app_iff. cbn [In].
        clear - a. tauto.   (*      a pure iff over In atoms; the bare tauto over the walk's context was 8.2 s u *)
      + (* that was the last batch: out *)
        rewrite Z.mod_small in K2 by (cbn [length] in LBS |- *; lia).
        destruct bs as [|b' bs']; [| cbn [length] in K2; exfalso; lia].
        destruct qs as [|q' qs']; [| destruct AB4].
        apply evtF_done.
        replace (Z.of_nat (length [b]) + -1) with 0 in TC3 by (cbn [length]; lia).
        replace (batches_bytes [b] - b_size b) with 0 in TC3 by (cbn [batches_bytes fold_right]; ring).
        eapply KONT; [exact FP2| rewrite EST2; reflexivity| | exact DR2| exact TC3| exact MUA| exact MI3| exact ST3].
        eapply xrec_equiv; [| exact XR2].
        intros a. unfold qprim_ids. cbn [qentries map]. rewrite !app_nil_r. tauto. }
    step. if_cases K1; zify_cond K1.               (* bnez a1 *)
    - (* more batches after this one: the tail is kept *)
      destruct qs as [|q' qs']; [cbn [qaddrs map hd] in K1; vm_compute in K1; exfalso; exact (K1 eq_refl)|].
      eapply KR; [reflexivity| exact TC| exact MUT| exact WMT| exact MI| exact ST].
    - (* the last batch: the tail := 0 *)
      destruct qs as [|q' qs'].
      + step.                                      (* sd zero,16(s0) *)
        eapply KR; [reflexivity| exact TC| exact MUT| exact WMT| exact MI| exact ST].
      + exfalso. inversion RQS' as [|? ? (_ & QSq') _]. pose proof RB as (_ & _ & POS1 & _).
        inversion POS1 as [|? ? _ POS2]. inversion POS2 as [|? ? QS1' _].
        cbn [qaddrs map hd] in K1. unfold abatch_addr, aslot_addr, aregion, K_REGION in K1. rewrite S24 in K1.
        unfold K_BATCH_CLASS, Q_BATCH_BYTES in *. rewrite Z.mod_small in K1 by lia. lia.
  Qed.

  Theorem dorec_spec2 : dorec_stmtA.
  Proof.
    unfold dorec_stmtA. intros until lo.
    intros ST CEIL LO MI TP E1 E2 HSEC AR AS AQ BY RB NDK QSEP TSEP TA RSTK ARNG CI HL HDM RT KONT.
    subst a1 a2 tp bytes. unfold DORC_STK in LO, TSEP.
    pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI. word_range sp SPR.
    (* the heap at entry, as DREC with every batch entry pending *)
    assert (DR : DREC H RNG L st X (flat_map b_chunks bs) m).
    { split; [exact AR|]. unfold ASEC_of in AS. rewrite sec_chunks_of_qplus in AS.
      destruct ARNG as (A1 & A2 & A3 & A4 & A5 & A6 & A6a & A6b & A6c & A7 & A8 & A9 & A10).
      unfold RSEC in A9. rewrite sec_chunks_of_qplus, Forall_app in A9. destruct A9 as (A9a & A9b).
      split; [exact AS|]. split; [exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A6a (conj A6b
        (conj A6c (conj A7 (conj A8 (conj A9a A10))))))))))))|]. split; [exact A9b| exact CI]. }
    destruct AQ as (TC & AB).
    pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp)] m) as MUF. pose proof (wmono_refl asegs m) as WMF.
    box DR. box AB. box AR. box AS. box KONT.
    iprefix.
    carve_frame 112%nat ST.
    do 12 step.                                  (* add sp,-112; sd ra .. s9 *)
    step.                                        (* ld a0,0(a1): the tmp cache's count *)
    step. step.                                  (* sd a2,8(sp); sd a3,16(sp) *)
    setreg 2 (Z_to_bv 64 (bv_unsigned sp - 112)) ltac:(f_equal; lia).
    assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 112)) = bv_unsigned sp - 112)
      by (rewrite unsigned_lit by lia; reflexivity).
    (* the facts the loop takes, derived once: the busy slots (awf), the layout (asec_wf), the footprint (arng) *)
    pose proof AR as AR1. unbox AR1. destruct AR1 as (AWF & _).
    pose proof AS as AS1. unbox AS1. unfold ASEC_of in AS1. rewrite sec_chunks_of_qplus in AS1.
    destruct AS1 as ((ALO & _ & WRS & _ & _ & SWF & _) & _). unfold qplus, set_qglob in WRS. cbn [a_nres] in WRS.
    pose proof (alayout_space _ ALO) as (SP1 & SP2 & SP3 & SP4).
    assert (S24 : size_of_class K_BATCH_CLASS = 8192) by (vm_compute; reflexivity).
    pose proof RB as (RBQ & RBN & RBP & RBB).
    assert (BSF : forall q, In q qs -> 0 <= qb_slot q /\ (qb_slot q + 1) * 8192 <= c_mapped_user (get_cls st K_BATCH_CLASS)
                                       /\ c_mapped_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF).
    { intros q IN. rewrite Forall_forall in RBB. destruct (RBB q IN) as (bb & INB & BS & BC & BSL).
      pose proof (busy_slot_ok _ _ _ _ AWF INB) as (_ & B1 & B2 & B3). rewrite BC, BSL, S24 in *.
      split; [exact B1| split; [exact B2| exact B3]]. }
    assert (KSF : forall c kk, In (c, kk) (qprim_ids (qentries bs qs)) ->
                    1 <= c < K_NUM_CLASSES /\ 0 <= kk /\ (kk + 1) * size_of_class c <= c_mapped_user (get_cls st c)
                    /\ c_mapped_user (get_cls st c) <= K_FREEARR_OFF).
    { intros c kk IN. unfold qprim_ids in IN. apply in_flat_map in IN. destruct IN as ([ch k0] & INE & INK).
      destruct ch as [c0 n0 | mb0 ms0 n0]; cbn in INK; [| destruct INK]. destruct INK as [EK | []].
      injection EK as <- <-. rewrite Forall_forall in RBQ. destruct (RBQ _ INE) as (b1 & ctx & INQ).
      pose proof (busy_slot_ok _ _ _ _ AWF INQ) as BO. cbn in BO. exact BO. }
    assert (NBK : Forall (fun q => ~ In (K_BATCH_CLASS, qb_slot q) (qprim_ids (qentries bs qs))) qs).
    { rewrite Forall_forall. intros q IN INK.
      pose proof AWF as (_ & _ & _ & _ & _ & W6 & _).
      destruct (W6 K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS, K_NUM_CLASSES; lia))
        as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND24 & _).
      apply NoDup_app_remove_l, NoDup_app_remove_l in ND24.
      rewrite Forall_forall in RBB. destruct (RBB q IN) as (bb & INB & BS & BC & BSL).
      unfold qprim_ids in INK. apply in_flat_map in INK. destruct INK as ([ch k0] & INE & INK).
      destruct ch as [c0 n0 | mb0 ms0 n0]; cbn in INK; [| destruct INK]. destruct INK as [EK | []].
      injection EK as EC EKK.
      rewrite Forall_forall in RBQ. destruct (RBQ _ INE) as (b1 & ctx & INQ).
      assert (EB : mkXBusy c0 k0 n0 BQuar b1 ctx = bb).
      { eapply (nodup_map_inj xb_slot _ _ _ ND24).
        - apply filter_In. split; [exact INQ| cbn; apply Z.eqb_eq; exact EC].
        - apply filter_In. split; [exact INB| rewrite BC; apply Z.eqb_refl].
        - cbn. rewrite EKK, BSL. reflexivity. }
      rewrite <- EB in BS. cbn in BS. discriminate. }
    assert (RQS : Forall (fun q => rng RNG (abatch_addr L (qb_slot q)) Q_BATCH_BYTES
                                   /\ (qb_slot q + 1) * Q_BATCH_BYTES <= K_FREEARR_OFF) qs).
    { rewrite Forall_forall. intros q IN. destruct (BSF q IN) as (Q0 & Q1 & Q2).
      pose proof ARNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A7 & _).
      pose proof (A7 K_BATCH_CLASS ltac:(unfold K_BATCH_CLASS, K_NUM_CLASSES; lia)) as A724. cbv zeta in A724.
      destruct A724 as (AR24 & _). change (get_cls (qplus st bs) K_BATCH_CLASS) with (get_cls st K_BATCH_CLASS) in AR24.
      unfold Q_BATCH_BYTES. split; [| lia].
      eapply rng_sub'; [exact AR24|]. unfold abatch_addr, aslot_addr. rewrite S24. lia. }
    assert (DSB : Forall (fun q => disjoint_from (drec_W L (a_nres st) (flat_map b_chunks bs)
                                     (sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs))
                                     (qprim_ids (qentries bs qs)) (Z_to_bv 64 (bv_unsigned sp - 112)))
                                     (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs).
    { rewrite Forall_forall. intros q IN. destruct (BSF q IN) as (Q0 & Q1 & Q2).
      assert (NBq : ~ In (K_BATCH_CLASS, qb_slot q) (qprim_ids (qentries bs qs)))
        by (rewrite Forall_forall in NBK; exact (NBK q IN)).
      assert (BEQ : abatch_addr L (qb_slot q) = al_space_beg L + 24 * 4294967296 + qb_slot q * 8192)
        by (unfold abatch_addr, aslot_addr, aregion, K_REGION; rewrite S24; unfold K_BATCH_CLASS; ring).
      pose proof SP2 as SP2'. unfold K_FREEARR_OFF, K_SPACE_SIZE, K_SPACE_EXTRA in Q2, SP2'.
      change (2 ^ 37) with 137438953472 in SP2'.
      pose proof (alayout_slot_disj L (abatch_addr L (qb_slot q)) 8192 ALO ltac:(rewrite BEQ; lia)
                    ltac:(rewrite BEQ; unfold K_SPACE_SIZE; change (2 ^ 37) with 137438953472; lia) ltac:(lia)) as (DT & _).
      pose proof (ad_ptr_res _ ALO) as DPR. pose proof (ao_space _ ALO) as SPR2. unfold adisj in DPR.
      unfold drec_W. rewrite SPU. unfold Q_BATCH_BYTES.
      apply disjoint_from_app; [| apply disjoint_from_app; [| apply disjoint_from_app; [| apply disjoint_from_app]]].
      - cbn [disjoint_from]. rewrite BEQ in *. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *.
        change (2 ^ 37) with 137438953472. repeat split; lia.
      - unfold farr_W. apply disjoint_from_flat_map. intros c INC0. apply in_map_iff in INC0.
        destruct INC0 as (i & <- & INI). apply in_seq in INI. cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.shad_div, !shlen_div. rewrite BEQ.
        unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES, ASHOFF in *.
        change (2 ^ 32) with 4294967296. repeat split; Z.div_mod_to_equations; lia.
      - unfold slots_W. apply disjoint_from_flat_map. intros [c kk] INK0. destruct (KSF c kk INK0) as (KC & K0 & K1 & K2).
        pose proof (size_of_class_facts _ KC) as (S1 & S2).
        assert (NEQ : c <> K_BATCH_CLASS \/ kk <> qb_slot q).
        { destruct (Z.eq_dec c K_BATCH_CLASS) as [EC|NEC]; [| left; exact NEC]. right. intros EK. apply NBq.
          rewrite <- EC, <- EK. exact INK0. }
        cbn [disjoint_from fst snd]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.shad_div, !shlen_div. rewrite BEQ.
        unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, ASHOFF, K_BATCH_CLASS in *.
        change (2 ^ 32) with 4294967296.
        destruct (Z.eq_dec c 24) as [EC|NEC].
        + subst c. rewrite S24 in *. destruct NEQ as [NEQ|NEQ]; [lia|].
          (*      nia over only the slot / space facts (over the whole walk context it was 9.4 s u) *)
          clear - NEQ K0 Q0 K1 K2 Q1 Q2 SP1 SP4. repeat split; Z.div_mod_to_equations; nia.
        + (*      the same, c <> 24 (the two sentences were 39 s u and 83 s u over the whole context) *)
          assert (KS : 0 <= kk * size_of_class c) by (clear - K0 S1; nia).
          clear - NEC KC K0 K1 K2 S1 Q0 Q1 Q2 SP1 SP4 KS. repeat split; Z.div_mod_to_equations; nia.
      - apply disjoint_from_flat_map. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
        assert (WF : sec_wf1 L (CSec mb ms n0)).
        { rewrite Forall_forall in SWF. apply SWF. apply in_app_iff. right. apply filter_In. split; [exact INC0| reflexivity]. }
        cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & SCL). destruct SCL as (_ & _ & SRES & _).
        cbn [sec_W disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.shad_div, !shlen_div. rewrite BEQ. unfold ASHOFF, ablk, AIMG_HI, KLS in *.
        repeat split; Z.div_mod_to_equations; lia.
      - unfold sec_hdr_W. apply disjoint_from_flat_map. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
        assert (WF : sec_wf1 L (CSec mb ms n0)) by (rewrite Forall_forall in SWF; apply SWF; exact INC0).
        cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & SCL). destruct SCL as (_ & _ & SRES & _).
        pose proof (sec_facts n0 ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
        cbn [disjoint_from]. rewrite BEQ. repeat split; lia. }
    assert (DSHI : forall A n, ATOP <= A -> 0 <= n -> (A + n <= bv_unsigned sp - 112 - 4096 \/ bv_unsigned sp - 112 <= A) ->
              disjoint_from (drec_W L (a_nres st) (flat_map b_chunks bs)
                               (sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs))
                               (qprim_ids (qentries bs qs)) (Z_to_bv 64 (bv_unsigned sp - 112))) A n).
    { intros A n HA HN HS. unfold drec_W. rewrite SPU.
      pose proof (ao_t _ ALO) as (_ & _ & T3 & _). pose proof (ao_ptr _ ALO) as (_ & _ & P3 & _).
      apply disjoint_from_app; [| apply disjoint_from_app; [| apply disjoint_from_app; [| apply disjoint_from_app]]].
      - cbn [disjoint_from]. unfold AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2 ^ 37) with 137438953472 in *.
        repeat split; lia.
      - unfold farr_W. apply disjoint_from_flat_map. intros c INC0. apply in_map_iff in INC0.
        destruct INC0 as (i & <- & INI). apply in_seq in INI.
        cbn [disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.shad_div, !shlen_div.
        unfold afreearr, aregion, K_REGION, K_FREEARR_OFF, K_FREEARR_MAX, K_NUM_CLASSES, ASHOFF, K_SPACE_SIZE,
          K_SPACE_EXTRA in *.
        change (2 ^ 32) with 4294967296. change (2 ^ 37) with 137438953472 in SP2.
        repeat split; Z.div_mod_to_equations; lia.
      - unfold slots_W. apply disjoint_from_flat_map. intros [c kk] INK0. destruct (KSF c kk INK0) as (KC & K0 & K1 & K2).
        pose proof (size_of_class_facts _ KC) as (S1 & S2). cbn [disjoint_from fst snd]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.shad_div, !shlen_div.
        unfold aslot_addr, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES, ASHOFF, K_SPACE_SIZE, K_SPACE_EXTRA in *.
        change (2 ^ 32) with 4294967296. change (2 ^ 37) with 137438953472 in SP2.
        (*      slots and their shadows lie below ATOP <= A; nia over only those facts (was 2.0 + 5.5 s u) *)
        assert (KS : 0 <= kk * size_of_class c) by (clear - K0 S1; nia).
        clear - HA HN KC K0 K1 K2 S1 SP1 SP2 SP4 KS. repeat split; Z.div_mod_to_equations; nia.
      - apply disjoint_from_flat_map. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
        assert (WF : sec_wf1 L (CSec mb ms n0)).
        { rewrite Forall_forall in SWF. apply SWF. apply in_app_iff. right. apply filter_In. split; [exact INC0| reflexivity]. }
        cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & _).
        cbn [sec_W disjoint_from]. rewrite !OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.FrameShA.shad_div, !shlen_div. unfold ASHOFF, ablk, AIMG_HI, KLS in *.
        repeat split; Z.div_mod_to_equations; lia.
      - unfold sec_hdr_W. apply disjoint_from_flat_map. intros ch INC0. destruct ch as [c0 n0 | mb ms n0]; [exact I|].
        assert (WF : sec_wf1 L (CSec mb ms n0)) by (rewrite Forall_forall in SWF; apply SWF; exact INC0).
        cbn [sec_wf1] in WF. destruct WF as (G1 & G2 & G3 & G4 & G5 & G6 & _).
        pose proof (sec_facts n0 ltac:(lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in MSR.
        cbn [disjoint_from]. unfold ablk, AIMG_HI, KLS in G2. repeat split; lia. }
    assert (LBS : Z.of_nat (length bs) <= 458752).
    { unbox AB. rewrite (abatches_to_length _ _ _ _ _ AB).
      pose proof RB as (_ & NDS0 & POS0 & _). apply slots_length; [exact NDS0|].
      rewrite Forall_forall in POS0, RQS |- *. intros q0 IN0. destruct (RQS q0 IN0) as (_ & B0). specialize (POS0 q0 IN0).
      unfold Q_BATCH_BYTES, K_FREEARR_OFF in B0. lia. }
    unbox DR. assert (DR0 : DREC H RNG L st X (flat_map b_chunks bs) m0).
    { eapply HIF; [exact DR| exact HL| exact MUF| exact WMF|]. apply Forall_cons; [cbn [fst]; lia| apply Forall_nil]. }
    clear DR.
    pose proof FR as FRc. destruct (proj1 (rw_cells_app asegs _ _ [_] _) FRc) as (_ & FRc2).
    destruct (proj1 (rw_cells_app asegs _ _ [_] _) FRc2) as (CBO & _). clear FRc FRc2.
    cbn [cells_size csize Nat.add] in CBO.
    replace (bv_unsigned sp + -112 + Z.of_nat 8) with (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 112)) + 8) in CBO
      by (rewrite SPU; lia).
    box FR.
    (* the end, [a1115]: the reloads, the frame given back, ret *)
    assert (KE : forall st' X' RNG' m' ra' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7'
                   s8' s9' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.do_recycle_st st bs ->
        xrec X (qprim_ids (qentries bs qs) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) qs) X' ->
        DREC H RNG' L st' X' [] m' ->
        rw_cells asegs m' T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
        munch ((T, T + 32) :: drec_W L (a_nres st) (flat_map b_chunks bs)
                                (sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs))
                                (qprim_ids (qentries bs qs)) (Z_to_bv 64 (bv_unsigned sp - 112))) m0 m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 112))) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
          (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp - 112)) gp (Z_to_bv 64 ATP) t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5'
                   a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10 s11 t3' t4' t5' t6')
              F (Z_to_bv 64 (addr! (AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_ + 0x104))) fc None m' (seg_rom asegs))).
    { intros st' X' RNG' m' ra' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9'
        t3' t4' t5' t6' FP' EST' XR' DR' TC' MU' MI' ST'.
      unbox FR. rewrite SPU in ST'.
      lazymatch type of FR with rw_cells _ _ _ ?cl =>
        assert (FR' : rw_cells asegs m' (bv_unsigned sp - 112) cl)
          by (replace (bv_unsigned sp - 112) with (bv_unsigned sp + -112) by lia;
              eapply rw_cells_munch; [exact FR| exact MU'|]; cbn [disjoint_from cells_size csize Nat.add];
              split; [lia| apply DSHI; lia]) end.
      assert (RSTK' : rng RNG' lo (bv_unsigned sp - lo)) by (eapply AFpZone.rng_fpk; [exact FP'| exact RSTK| zhi]).
      iprefix.
      do 11 step.                                (* ld ra,104(sp); ld s0 .. s9 *)
      step.                                      (* add sp,sp,112 *)
      release_frame FR' ST' (bv_unsigned sp).
      setreg 2 sp ltac:(apply bv_eq; rewrite ?unsigned_lit by lia; lia).
      step.                                      (* ret *)
      apply evtF_done. unbox KONT.
      eapply KONT; [exact FP'| exact EST'| exact XR'| exact (arep_hq_of_drec _ _ _ _ _ _ HSEC DR')
                   | exact (proj1 (proj2 (proj2 DR')))| exact TC'
                   | | exact MI'| exact ST'].
      eapply munch_trans; [eapply munch_weaken; [| exact MUF]| eapply munch_weaken; [apply drec_recy_sub; lia| exact MU']].
      intros xq OK. cbn [outside] in OK |- *. unfold recy_W, DORC_STK in OK. destruct OK as (_ & OK).
      apply outside_app2 in OK. destruct OK as (OK & _). cbn [outside] in OK. split; [lia| exact I]. }
    assert (BLO : Forall (fun q => abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP) qs).
    { rewrite Forall_forall. intros q IN. destruct (BSF q IN) as (Q0 & Q1 & Q2).
      unfold abatch_addr, aslot_addr, aregion, K_REGION. rewrite S24.
      unfold Q_BATCH_BYTES, K_FREEARR_OFF, K_SPACE_SIZE, K_SPACE_EXTRA, K_BATCH_CLASS in *.
      change (2 ^ 32) with 4294967296. change (2 ^ 37) with 137438953472 in SP2. lia. }
    step. if_cases K0; zify_cond K0.             (* beqz a0 *)
    - (* no batch: out at once *)
      try rewrite Z.mod_small in K0 by lia.
      assert (BS0 : bs = []) by (apply length_zero_iff_nil; lia). subst bs.
      unbox AB. destruct qs as [|q qs]; [| destruct AB].
      apply evtF_done.
      eapply KE; [exact (AFpZone.fpk_refl L RNG)| reflexivity| exact (xrec_refl X)| exact DR0| exact TC| exact (munch_refl _ m0)
                 | exact MI| rewrite SPU; replace (bv_unsigned sp - 112) with (bv_unsigned sp + -112) by lia; exact ST].
    - (* the batch loop *)
      step.                                      (* mv s0,a1 *)
      step. step. step.                          (* auipc a1,0x9f; li s5,1; add s1,a1,-1704 *)
      setreg 9 (Z_to_bv 64 AINSTANCE) ltac:(unfold AINSTANCE; apply bv_eq; rewrite ?unsigned_lit by lia; vm_compute;
        reflexivity).
      step.                                      (* sll s5,s5,37 *)
      setreg 21 (Z_to_bv 64 (2^37)) ltac:(apply bv_eq; vm_compute; reflexivity).
      step. step.                                (* add s2,s1,64; add s3,s1,688 *)
      step.                                      (* j [a1115] *)
      apply evtF_done.
      unbox AB. unbox AS.
      assert (AB0 : abatches_to L m0 bs qs 0).
      { eapply abatches_to_munch; [exact AB| exact MUF|]. rewrite Forall_forall in BLO |- *. intros q0 IN0.
        specialize (BLO q0 IN0). cbn [disjoint_from]. unfold Q_BATCH_BYTES in *. lia. }
      eapply outer_loopA with (bs := bs) (qs := qs) (cs := flat_map b_chunks bs)
        (hs := sec_chunks_of st ++ List.filter is_sec (flat_map b_chunks bs)) (ks := qprim_ids (qentries bs qs))
        (T := T) (nres := a_nres st) (lo := lo) (H := H) (L := L) (st := st) (X := X) (RNG := RNG) (k := k).
      all: try first [ reflexivity | exact CEIL | exact MI | exact CBO | exact RT | exact TA | exact RB | exact NDK
                     | exact NBK | exact RQS | exact DR0 | exact HL | exact HDM | exact DSB | exact QSEP
                     | exact (conj TC AB0) | (intros a IA; exact IA)
                     | (intros EB; subst bs; cbn in K0; lia)
                     | (rewrite SPU; replace (bv_unsigned sp - 112) with (bv_unsigned sp + -112) by lia; exact ST)
                     | (rewrite SPU; lia)
                     | (rewrite SPU; eapply rng_sub'; [exact RSTK| lia])
                     | (pose proof (rng_bounds _ _ _ RT); lia)
                     | (apply DSHI; lia)
                     | (apply DSHI; [exact TA| lia| lia]) ].
      intros st' X' RNG' m'. do 21 intro. intros FP' EST' XR' DR' TC' MU' MI' ST'.
      eapply KE; [exact FP'| exact EST'| exact XR'| exact DR'| exact TC'| exact MU'| exact MI'| exact ST'].
  Qed.
End W4.

End CANSEC1.
