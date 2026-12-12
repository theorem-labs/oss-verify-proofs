(* reloc-zl14c *)
(* [U14B] A2 2026-11-12: the 1.4 uncompress chain.  This text is a 3-way merge (tools/merge3.sh run tail1) of the view's
   text, the 1.3.1 ASan twin (base) and G's 1.4 ASan twin U1A/U2cA_tail moved by tools/g2b.py; G's reloc tag was *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import FunctionalExtensionality.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree AsanCtrl AsanEmbed AsanProgDeps Harness.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg RtCells AProto ABase ABytes AMalloc_iface AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2A Require Import U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.U1B Require Import U2BObj U2BClient U2BIface U2BGlue U2BIfaceS InfBBase InfBIface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.U2A Require Import U2cA_glue.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.U1B Require Import U2cB_pre U2cB_loop U2cB_epi U2cB_inv U2cB_loopA.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_U2cB_tail () := KReplay.lz_vm "##d^I47Corelib7Numbers7BinNums1Z00C46Stdlib5Lists4List2InI:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW5BothW5ABase6ablock00K!t?~!t?71!t?~!t?3kind02K!wN?!sD>8positive!sKI3!sK,4Init9Datatypes4list02I!sF15Logic2or00!s@83and00C5!y=&6ZArith6BinInt1Z2le!sB>t!sB<3pow!uEG1!sh=add!sC<6shiftrC!xS~!xS/8ablk_lin!t?~!t?07AIMG_HI!yk@1C9!t\x3Lib8RunConst4ATOP!um~!um&=AM!sE%iface<aclient_addr!tK~!tK83aciC!|98not!xo~!xo09in_rangesI!~N<prod00K!sFA1!#36A1C<!uH}3U1B9U2cB_tail7CANSEC14Tail:uspa_facts!~a=subC45stdpp9bitvector;definitions;bv_unsigned!|:>N!#5m:eq!#5R=6modulo!|tz6Common7RunDraw:atop!xa%!t_<7div_mo!#5m<3mul!sC=div!sC<=mod_pos_bound!sMAneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL4!tA3>pow!th$nonneg!x684True!x8>:pow!sf+!sJ&9micr!t`$:ZM!s1';!s_%!xT$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!~8/!#8k5!t_L2!#3#;3nat!sEC1!vBN2!sRN1I!#4e@!wb76VarMap1t!us8!sD,1!sD@2I!sD?!tF75Tauto8GFormula08I!wAC7!sQ'!#Hn+!su35eKind!u|=uni!t\?4kind!u`8!t|37!sJF4K!uHL1!zu>5PExpr!sI8!st13Op2!#:X>!us$!sF=6option!z/8!tZ2!sIF3!sIE5!uHI5!w1F!sqJ3!yO<8B!sq&!sH6!||-CZ!sT$Checker_soundK!#;j:!}D>bool!#?k>!sF$1!tZA=!tZ0!sR6!}6&4f!{y5!ts%5False!tV4!#LQ,1!uS9or01!#Jd~!#Jd/in_block!#?r9x00!#J~~!#J~/in_fake!#@jy4Spec9AsanEmbed4shad!xE69SatDivModCZ_mod!#=9%!s,&!},E7!xB<2!{1:x!x\~!x\27ab!#L,~!#L,,!t>,siz!xA~!xA/6ASHOFF!#M>78eq_ind_r!#4yC!#?i%5!sOK7!y&E4!#D3;?!#V2$_div_pow2!u286eq_sym!#Q&~!#Q&6;shad_un!|7%!#BO:fst!sC=snd!uH<ind!#9qE3!zi~!zi0?ablk_clear_band!tF~!tF03KLS".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.

(* [comment removed for export] *)
Lemma uc_byte_of_c1 : forall m s b, rw_cells bsegs m s [C1 b] -> 0x67f000 <= s -> m (wa s) = Some b.
Proof.
  intros m s b [[_ (A & B & H)] _] Hs. cbn [cells_bytes cbytes app length] in B, H.
  specialize (H 0%nat ltac:(lia)). cbn in H. rewrite Z.add_0_r in H.
  rewrite <- (mrd_no_image bsegs m s (s + 1) s (no_image_asan s (s + 1) Hs)) by lia.
  rewrite H. cbn. reflexivity.
Qed.
Lemma uc_mem_eq_single : forall (mp m' : amem) A b, 0 <= A -> A + 1 <= 2^64 ->
  munch [(A, A + 1)] mp m' -> m' (wa A) = Some b -> m' = write_to_mem mp (wa A) [b].
Proof.
  intros mp m' A b HA HB MU Hb. apply functional_extensionality. intros x.
  rewrite write_to_mem_spec by (cbn; lia). cbn [length]. change (Z.of_nat 1) with 1.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
  destruct (Z.eq_dec (bv_unsigned x) A) as [E|NE].
  - replace x with (wa A) by (rewrite <- E; unfold wa; apply Z_to_bv_bv_unsigned). rewrite Hb, wa_unsigned by lia.
    replace (A <=? A) with true by (symmetry; apply Z.leb_le; lia). replace (A <? A + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn. rewrite Z.sub_diag. reflexivity.
  - rewrite MU by (cbn; lia).
    destruct (Z.leb_spec0 A (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (A + 1)); cbn [andb]; try reflexivity. exfalso; lia.
Qed.

(* [comment removed for export] *)
Lemma lb_remove_hd : forall p A n LB, ~ In p (hb_ids LB) -> lb_remove p (HB p A n :: LB) = LB.
Proof.
  intros p A n LB NI. unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
  { exfalso. cbn [ab_kind abkind_eqb] in Y. rewrite N.eqb_refl in Y. exact Y. }
  clear N. induction LB as [|b LB IH]; [reflexivity|].
  unfold hb_ids in NI. cbn [flat_map] in NI. fold (hb_ids LB) in NI.
  rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros X. apply NI. apply in_or_app. right. exact X.
  - exfalso. apply N. destruct b as [[q|c] bA bn]; cbn [ab_kind abkind_eqb] in *; [| exact I].
    destruct (N.eqb_spec q p) as [->|NE]; [exfalso; apply NI; left; reflexivity| exact I].
Qed.

(* [comment removed for export] *)
Lemma f8arr_blob : forall m A n f, f8arr bsegs m A n f -> exists bs, rw_cells bsegs m A [CB n bs].
Proof.
  intros m A n f [HB HW]. exists (map (fun i => Z_to_bv 8 (f (Z.of_nat i))) (seq 0 n)).
  rewrite length_map, length_seq in HW.
  split; [split|].
  - cbn. split; [rewrite length_map, length_seq; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact HB.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact HW.
Qed.

Section Tail.
Variable AI : AMallocIface.
Notation CI := (aci AI).
Notation FB1 F := (mkABlock (ABFake 0) F 64).   (* [comment removed for export] *)
Notation FB2 F := (mkABlock (ABFake 2) F 256).
Variable fflag : alayout -> Z -> Z -> Z.
Hypothesis AI_fake_flag : forall L RNG st LB m cls F N,
  AHEAP AI L RNG st LB m -> In (mkABlock (ABFake cls) F N) LB ->
  rw_cells bsegs m (fflag L cls F) [C1 (Z_to_bv 8 1)] /\ rng RNG (fflag L cls F) 1
  /\ ablk (fflag L cls F) (fflag L cls F + 1) /\ fflag L cls F + 1 <= ATOP
  /\ (forall b, In b LB -> fflag L cls F + 1 <= ab_addr b \/ ab_addr b + ab_size b <= fflag L cls F)
  /\ ~ in_ranges CI (fflag L cls F).
Hypothesis AI_fake_release : forall L RNG st LB m cls F N,
  AHEAP AI L RNG st (mkABlock (ABFake cls) F N :: LB) m ->
  AHEAP AI L RNG st LB (write_to_mem m (wa (fflag L cls F)) [Z_to_bv 8 0]).
Hypothesis END : forall withwin, inflateEnd_stmtA AI withwin.

Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32).
Variables (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Variables (L : alayout) (SPA Fu F1 FLG lo : Z).
Variables (S D n : Z) (payload : list Z) (ps : AsanCtrl.aptr) (LB0 : list ablock).
Variables (j8 j16 : list byte) (n0 : Z) (trc : list Z) (m0 : amem) (RNG0 : footprint) (sR : APS).
Notation SP := (bv_unsigned sp).
Variable SL : Z.   (* [comment removed for export] *)
Hypothesis ESL : SL = SP + 8.
Notation DL := (SP + 16).
Notation Zs := (Fu + 32).
Notation SHF := (Z.shiftr Fu 3 + 2147450880).
Notation OB := A_OUTBUF.

Hypothesis LOC : ATOP + 4096 <= lo.
Hypothesis LOS : lo <= SP - UC_STACK.
Hypothesis ESPA : SPA = SP - 160 - SP mod 32.
Hypothesis SP16 : SP mod 16 = 0.
Hypothesis SPTOP : SP + 48 < al_top L.
Hypothesis FU256 : Fu mod 256 = 0.
Hypothesis FUB : ablk Fu (Fu + 256).
Hypothesis F1128 : F1 mod 64 = 0.
Hypothesis F1B : ablk F1 (F1 + 64).
Hypothesis F1IN : In (FB1 F1) LB0.
Hypothesis LBH : forall b, In b LB0 -> ablk (ab_addr b) (ab_addr b + ab_size b).
Hypothesis SBK : ablk S (S + 7176).
Hypothesis OBC : exists iv, In iv CI /\ fst iv <= OB /\ OB + 262144 <= snd iv.
Hypothesis S0SP : bv_unsigned s0 <= SP.
Hypothesis TPE : tp = Z_to_bv 64 ATP.
Hypothesis EFLG : FLG = fflag L 2 Fu.
Hypothesis UF1 : In [AFREE_PC; RA_END_ZFREE_W] (al_U L).
Hypothesis UF2 : In [AFREE_PC; RA_END_ZFREE_S] (al_U L).
Hypothesis RFU0 : rng RNG0 Fu 256.
Hypothesis RSFU0 : rng RNG0 SHF 32.
Hypothesis RF10 : rng RNG0 F1 64.
Hypothesis RSDL0 : rng RNG0 (Z.shiftr DL 3 + 2147450880) 1.
Hypothesis RSSL0 : rng RNG0 (Z.shiftr SL 3 + 2147450880) 1.
Hypothesis RSTK0 : rng RNG0 lo (al_top L - lo).
Hypothesis RIMG0 : rng_aimg RNG0.
Hypothesis N26 : 0 <= n < 67108864.
Hypothesis N0R : 0 <= n0 < 67108864.

Notation UINV := (uc_inv AI ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG lo S D n payload ps LB0 j8 j16 n0 trc m0 RNG0 sR SL).
Notation LBN := (LBn Fu S ps LB0).
Notation UEND := (uc_end AI gp tp FR fc ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L SPA Fu FLG lo S D n payload ps LB0 j8 j16 n0 trc m0 RNG0 sR SL).
Notation UPF := (uc_PF AI sp LB0 SL).

Lemma uspa_facts : SP - 176 <= SPA <= SP - 160 /\ SPA mod 32 = 0.
Proof. rewrite ESPA. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
Definition uc_final (u : unit) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => fp_le RNG0 RNG' /\ exists (av q5 q6 q7 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp q5 q6 q7 s0 s1 av q11 q12 q13 q14 q15 q16 q17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 q28 q29 q30 q31)
             FR (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ mem_inv bsegs m' /\ stk bsegs m' lo SP /\ aps_rest s' = aps_rest sR
    /\ AHEAP AI L RNG' (aps_m s') LB0 m'
    /\ magree bsegs UPF m0 m'
    /\ (exists obr, rw_cells bsegs m' OB [CB (Z.to_nat 262144) obr])
    /\ (exists slv, rw_cells bsegs m' SL [C8 slv]) /\ (exists dlv, rw_cells bsegs m' DL [C8 dlv]).   (* [comment removed for export] *)

(* [comment removed for export] *)
Lemma uc_keep2_client : forall a,
  In (FB2 Fu) (FB2 Fu :: LB0) ->
  (SPA <= a < 2^47 \/ Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256 \/ SHF <= a < SHF + 32) ->
  aclient_addr CI (FB2 Fu :: LB0) SPA a /\ ~ in_ranges [(Zs, Zs + 112)] a.
Proof.
  ltac2:(KReplay.run1z (kr_t_U2cB_tail ()) [] "#%U8p%1p%2p%3p%4p%5p'2p'3g0000S10g000NS11g000eS12g002VS13g004GS14g0068S15g006VS16g007;S17O1O1S18O1S19p,2FuQ15Q16!s%:!sU&:O1S1;O1S1<O1S1=O1S1>!sA%?O1S1@O3S1Ag007`S1BQ12Q1Ap,3LB0O3S1CO3S1Dg008@S1Eg008ZS1Fg0095S1Gp,3SPAf1O2g009QS1Hf1g009mS1IQ18Q!u9$:JS1JQ!s%,!ti,KO1S1LO1S1MO1S1NO1S1OO2S1PO2S1QO2Q1EQ1FQ1G!ud$f1O2Q!t1&:oS1R!uz,!uL$SO2S1TO2!s^-Q!sK/!v;/JQ!v7%UO1S1VO1!s$%S1WO2S1X!t8+!sf,@O2S1Y!t'%!t$&g00;L!t,,J!uN+ZO2S1[!wc@!s%8J!s%O!t:&\!u2'!s$3S1]O1S1^!sF;!sN,_O2S1`!uj/Q1`Q!vm%aO2!s$'g00;lp,2rc!uj&Yp,3FUBO4!v0%g00=]!sA$O2S1b!s;+?MS1c!s>+d!v]'Yg00?kS1e!sy$O1O2S1f!vw%Q1Y!v[$!zt$gO2Q!y#%hO2S1iO2S1j!wL&bQ1jQ!zM$ATS1k!sp$g00CQ!tu'AIO2S1lQ1C!zi&4O5g00EES1mg00E^S1nQ1Bg00GPQ10Q10O2S1og00H0!s6%Q1T!t`$T!x=4!w@&S1p!s,%qO2S1rO4S1sg00HPS1tQ1oO1O3S1uf4O2O1O2f0!u++Q1dQ1i!s/$!u0%Q!tw/8O5Q1mQ1nQ1uf8!sc,!sZ+fQ1h!sc;<!sc/<!sc,fQ1hg00I0!s_$!wf&K2S1vg00KOg00L9S1wQ1>O1p,2spO2S1x!up4L!yT/yO2!tD%O2Q!~p'Q1vQ!s^66Q!~Q%zO1S1{!sk+2O2S1|O2S1}g00LWS1~Q10g00M1S20!sx'SO2Q1cO3S21!xl&}Q21!ux;A!ux/A!ux,}Q21g00M!y8%O1!zL'!}aS!s%;!}d;6Q1]!vR+22O1!s$[S23Q!|B-!u3$!s5'!u=~!u=&!#3TC!s$D2S24O2g00OBS25!#3P%gO2S26!ww$~!}&$g!xY&7O1!s9%!sO&Rg00OcS28Q1gg00P@S29!sj/:O2Q20!s8/;O2O3pB1000S2<g00P]S2=!sH/>Q1HQ1c!s4&?!y$'cQ2;O2S2@Q1HQ2;!sE$O2!sp'Ag00QDS2B!sp/C!sp$!u2$!z`%!s4$2;!wm%2;!s?$!sj,Dg00QkS2E!sj/FQ27!u|&2:!u|$!sU'Gg00RQS2H!sU/I!sU-;!#6c$!sW+J!sh$0!tG$0Q!w3%!y:%>O1S2KO2S2L!w;,2K!w;&M!w;/1Q1RQ28Q2KQ!w1%1Q!s`%N!w1+!s8'O!w1/PQ!w+%!sC'Q!w+&2K!#<0+cQ2OO2S2R!w%$O!sB$!v=,SQ!v|%!sh'T!sL$K!v|/2K!sh$!v|$O!v|2UQ!vw%!se'VQ2M!u`'N!vw0WQ!vr%!sP'X!sP-O!s?$!sR,Y!sc$0!t=$!vr'!#>\%2Z!{#-@!vj&[!{#3Q28Q1@Q!zu+!s`$\!zu/!s8$]!vj/^Q!zp+!sC$_!zp'@!vj0]O2S2`!v6$]!sB$!v',aQ!zh+!sh$b!sh$@!zh0@!sh$!vj$]!vj2cQ!zc+!se$dQ2[!v@'\!vj0eQ!z^+!sP$f!sP-!#>[%!sR+g!sc$0!t=$0Q25!#9%&<O1S2hO2S2i!z\-h!vp&j!vp'!sU$!zZ%hQ29Q1xQ!s\%k!vl$!s6,l!vj/mQ2=!sA,n!zT'h!vh0lO2S2o!vh$l!sB$!v%,pQ2B!sf,q!sJ$h!zR0h!sf$!vf$l!vf2rQ2E!sc,sQ2j!uT'k!vd0tQ2H!sN,u!sN-lQ1x!sN,v!s_$!s=%!v`+SO2S2w!zJ-S!vX&x!vX51S!vX&!s\%y!vX+!s6%z!vX/{!vX&!sA%|!zB'S!vX0zO2S2}!u~$z!sB$!us,~!vX&!sf$30!sf$S!z@0S!sf$!vX$z!vX131!vX&!sc%2Q2x!v0'y!vX/33!vX&!sN%4!sN-z!vX/35!s_$!s=%0g00S7Q18Q1OO2S36!uQ'8!#<N%c!s?$!s<'P!td'!sr'7!sK'8O2S38g00S_S39g00T;!s|%f1O3pB0000i202HapB0120S3:Q38Q39!sf'!t$/!sF$;Q10!s%1Bg00T_S3<g00UKS3=g00V7S3>!u=%V`S3?!s1%WIS3@!s1&jS3A!#JP$2S3Bg00XHS3C!sC%Y1S3DQ!s%-g00YPS3EO1O1S3FO1S3GO1S3HO1S3IO2S3JO3Q!t@$Q!sk$Q3GO2S3K!s:1FO2S3LQ!t]$Q3B!s='DQ!t$$2S3MO3!s$%Q3=!sa1DQ3I!sJ%N!s?'!sl+K!tJ,LQ!sj'g00YoS3O!s@'M!sp'EO2S3PO3S3Qg00Z[S3R!#L;$Q1tQ3<O1!sb$[GS3S!s5$g00[gS3T!sc$!s+,g00\ES3UQ10O1f5!s;,cS3VQ10f4O2S3Wf5Q!sJ&O4O4!sN'!s+'!sO$3O2S3Xf2!sO,!s[21!sU'!t;1!s65!su$5O2S3Y!si1O4O4g00]AS3Z!s;$g00]_S3[g00^CS3\!s;'^nS3]g00_MS3^Q3^g00_mS3_Q3[Q!sL&Q3]Q!sB$Q3_g00`MS3`!sB:a1S3a!sB;US3b!vQ%b@S3cQ10!#8n$3dg00bcS3eQ!s<&cO2S3f!u8$cJS3gO7O6g00cjS3hQ3^O1Q!t49Q!t/'dLS3i!sq$VO2S3jQ3eg00doS3k!sG%eRS3l!va$dQ!sP&MO2O3!s3'zO2S3mO3O4Q!tM$8Q!tH+!v68!s=<!tv>Q3fg00f5S3n!uo'gO2S3o!tC&!tA'g00f\S3p!t/Zg@S3q!uN'7O2S3r!t/+!sc@rQ3nQ!t\+!u{_`!u1VoQ3eQ3f!tL'6S3sQ!xlGQ!x\$Q!xW$Q!xR&o!uu'{!xR%r!xGO!t:@m!tt0!toJr!uQ18!s$%g00gg!s],_O2S3tg00hIf0f2g00i;g00iUS3ug00j5S3vO2Q1~Q!s6%Uf0f2O2Q3vO!|_$kA!uh$cf1O3O4S3wi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8Q!#:Z12[g00k`S3x!#;'$!#=/$f3!#G;'f5O2f2!#?Y+Q!#NK,!uV$1Hf2!#NF/Q27Q!su'S3y!sx&5!sx'gf6O2f3!sx-!sG%4!#AG$3zQ3z!#=a-!s+2124!s+$5!s+$6!s+$7!s+$8f0fBfPp,2FufAfOfGfTfUp,5FU256O9i297__arith!vp$9i2:9__sat1129!s9$:i2;!s9'30!s9$;i2<2r3!s2$<i2=2q!s2%=i2>3H24!s3$>i2?3H2!s@%?i2@3H22!s3$@i2A3H21!s3$Ai2B3H2!t#%Bi2C2r!sL%Ci2D2q!s2%Di2E3H1!t_%Ei2F3H18!s3$Fi2G3H17!s3$Gi2H3H16!s3$Hi2I3H15!s3$Ii2J2r!t@%Ji2K2q!s2%Ki2L3H1!u$%Li2M3H1!u$%Mi2N3H1!tN%Ni2O3H1!sZ%Oi2P3H1!u$%Pi2Q2r!s2%Qi2R2q!s2%Ri2S2H!u#%Si2T2H!t~%Ti2U2H!t}%Ui2V2H!t|%Vi2W2H!t{%Wi2X1r!s1$Xi2Y1q!s1$Yi2Z2H!tx%Zi2[2H!tw%[i2\2H!tv%\i2]2H!tu%]i2^2H!t\%^!#E2&;!yg$g00l=S3{!#]#7F!#]#-FO2S3|O1S3}!#iY,!sN&!{N$FQ1PO!#i@-!z&%!sD,!#i^2X!sB-!#hu/`!s?-!#fL'!tq8GO5fD!t[0G!s`%G!t[&g00lXS3~!sJ0H!sJ%H!u#/nQ1l!s?%Eg00m2S40Q1CfH!si$ncS41!~u'F!u9-!#]]&f0!sy%0!sy40!sg$o=S42Q1Cf0!uC%S43!~7&Ig010mS44f0O1O3O2i2_2a'pB012_!sS%g012XS45!#UG,46!#3j$!#UA$!#Ii&2KO2Q2R!#Ia/47Q45!#NW'48!#I/&xO2S4!#I=&2hO2Q2o!s_1:Q36Q37Q3:Q3;Q4!#^7'fBO3!sl'gO2Q2@!sX';!t9&1SO2S4<Q!t-+1SO2Q2}!t-1=!sz,@fD!sz,@O2Q2`!sL'>!w='!#F{$Q!#Ft%!#E%/!vo$?f1!#E%+S4@Q!#Dy%!#;p;!#@0VrQ!#@'+!#rs%2S4A!#;b%S4B!sfA4AQ3ng013I!st$!#A|$8O2Q1wQ1N!xn$!#@M&S4C!#=6'4CO8Q3tQ3w!}z$!~4%!~F%!#:s$!#:k$5!z`-Gf0f!tj$DQ!#tD$!s:$1!vI%E!#:5%P!#:5+!#92-f0fP!#lA'!#3a$!#8O%!s+$;i2`!#8U'!tZ%`i2a!s9+!tg%ai2b!s9+!sk%bi2c!s9+!#4m$ci2d!s9+!#5J$dO3i2e1K!uI$ef0O1!#3W1!~@,!#3W4!sB,!#3W1!s?,!#3W,!s}0!~s,!s}5!sB,!s}2!s?,!s}&!#4T7IO5f0!t:/I!s]%I!t:&g013lS4F!#4S/J!sJ%J!#3X3JO2S4GQ1EQ!#4Q$!s6$HQ!#4O-!#3d'KQ!#3_+!#3Y&S4IO2S4JO2Q4FQ4GQ4JQ3~Q4HQ4Ig014FS4KQ12!s%$FQ11Q12f0Q1CO3S4L!tq%g014`S4Mf0O1fK!tw%KQ1RQ!s9%g016PS4N!tH$2S4O!v:%i2f1b!tT$fQ1AQ3{Q1!#7b%Q4MQ1AO1S4P!un-RQ4PQ4N!s@$O2S4QO!z|$RfIQ46Q47Q48Q!#4T<DO3Q4;Q4<Q!#3p0FO3Q!#3\;!#3=[!~XH!#I]&r!~Y'SO2S4SO3S4T!~W+!#Hd+!t8idO3S4U!#4P'VO7S4W!#3VR4DQ!#|V%f!u,'X!{p'!#3U'Rf1!#fB%O2S4Y!#3_7!$$&$!#3^8!#3Q$!#3D$!#37$!#3&$!~u%Q4ReO4O4!#Y5$!~|6Q1X!|g-!}_2!s?,a!~\2Q1X!z2-!s]2!s?,a!~<<K!~<,Q1X!{u-!sr%!~52L!sE%L!~5&S4Z!~8,LO2S4[!~8,!s6$\!~89M!~84S4]O2S4^O2S4!~E$`!~>$[Q4_!~>$\Q4^Q!~9/!~+'!}l&fM!ti%MQ!}g'!}b:P!u;,!}J'afK!}JGFO3S4b!}M8HO3S4c!}Pv!#=g@!}G2WO2S4dO3Q3qQ!#=m'Q4V!}M-!|KU1G!|F&WO2!$-1-f0!|=+Q!|=:T!|=^a!|=:!{B'!zg,a!zg'4ZQ!yL/4F!yL-0Q4]!#QY$Q1vfLg018@S4e!xn%f!y8$!#G=3Q4f!t3$Q4f!{V+g!{V+!sD$S4hQ42Q1C!s4&iO2S4jO2!{M&LQ44Q4fO1S4kO3!t`$gQ4j!s/$hQ4i!ti&10!|4,!#Hx/1!{R$3Q14f2O1f1f0O3Q1CO3!ty%f1!uI,OQ!uD'l!u'&lQ1R!sY$2S4m!wo%i2g1n!vl$gO2i2h1A!s3$hO2i2i3cls!s5$iQ18!th6!t_09!t[@N!t[+n!t[&nQ!tR'!tM'!tH%!|P%!t;+!t21!yU%!t51!sW%!t8+M!t8+o!t8&o!$8Q&!#Kt&!tA'Q1@!~h/!tH&!xQ-Y!so%pfKg019mS4qQ10!#y/+!$;g$Z!sK%r!|+3_O2S4s!#44+1RQ4s!#9c%tO!#7='!u52N!s_$O2S4u!tV&u!tV&!|S$ei2j1z!u5$j!t<+Q2:!t=&v!#76,RQ4v!t=&w!t=$26Q2<Q2>Q2AQ2CQ2DQ2FQ2GQ2IQ!$$72LQ2PQ2QQ2SQ2TQ2UQ2VQ2WQ2XQ!#|m2ZQ2^Q2_Q2aQ2bQ2cQ2dQ2eQ2fQ!#yS2iQ2mQ2nQ2pQ2qQ2rQ2sQ2tQ2uQ!#vC2wQ2{Q2|Q2~Q30Q31Q32Q33Q34Q!#s;0!#7=/!yE&!s%%BQ3<Q!#nK+!#ny$@!s+$AQ1;!#B^$x!#na&HO2S4y!#o<&g01:KS4!#tD$1;4S4{!t@$KO2S4|Q3L!#oe+!s~$4xQ3MO3S4}Q!s[$Q!sV%1gO2S4~Q3PO3S50!#pv&RO2!tm'!#q%&4yQ3QO3!t~,50!sp'~Q4y!s^+O!#pA,O3!#PH2!#na/2!s<1Xf4!#oT,!s2-S51!#oW54!sd1W!sd=2O4O4!#:gC!s=:s!#f/O!#gx7JQ1U!x;$5!v0$jO3S54!#h'L!#<P[53!#<P&_O2S55O3S56!#<S0!#FSK56Q4SO3S57!#GZ5!#j4Vj!#iW/S58!#HQB!#UzF!w?&g01;]S59!u;&55O3O3S5:!ulH5:Q3nQ!#I3'!#kC&!#?dF!s+$6!s+$7Q!~I/!#hA'1!#hA+4!#hA$S5;!#hD+!#7?&4!wy&<!#iE,RQ5<!#6$$5=!|u$3z!#:`%3!#7?+4!#7?&5>!#7?$5>Q1Rf3!#A&'!#i7Lf0fPfOfs!#:3$UfVf]O7!#AG9<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!#C=$Q1[g01<@S5?!#<7%Z!#H;<!#H+-!#Gu$!#^w2!#4<$!#43+!{3@f!{3$!}q%ZO2!zu+!z@9Q!#`Q%ZO2f!#h>$9S5!w@%!#F3GO3f0O7Q4pe!#~T&!$%a$1<i!|O$kfLg01=EfL!#~v'!#F]1n20110!s#$2!s/$!s'$!sF$^!sF]Q3|Q41Q1o!s%$!#B@$of0Q1uO3S5A!{c%g01?AS5B!|w%f0O3S5C!#[h'g01?^S5D!sD/E!{o%i2k2iv!tR$kQ3xf0!t4&!t#'Q5C!#Q?+!s['!tU,1!tU$!sQ'!tM'1O3!#IX+!tE+1O3!}g%!t4$!se$3!se84O3fN!se%N!se,4!se&1EQ1~!tt$sf5O3Q3xQ3xf1!s;,6!w|$@;!s5%!vT'!u@$R!s|%R!u@&Q3xi2l2Hr!~I$l!u|&!t\1Q1sO3fQ!s_%Q!t]+!s=$O!#Tz-!#Sj%!t1+!#nO7!sD,!#`w4!sB,!#U_1!s?,!#av+3xfP!tF0S!sK%S!tF'!#RpEN!#]<9PO3Q4>p-0!s%/Q1!s%5!#C@1N!#AZ,!s8%K!$3B,QO3!#B6/!#AT&!#AR8!s+/Yf6!#@b,3!s2-!#k<,f6!sa7VQ10f6O2!sh0!#AX-!$2x,!#ASE!#=%7g01@WS5F!sB7f8O6!#5<A!#AS$<O2S5G!#^|,k!sC-J!#G,&5H!#?e%I!#5n&qO2S5JO3S5K!#?xL!#?@V!t=$23O2!#nD,!$^U%2S5L!#7C&!u}:9O6!tfy!#@l'!v-&y!$-5$!tq+KO2S5M!tlB:!tlH!#E@EHQ3!#Z_%!v0,!ukwM!t1$G!uMB;!uMe!vc%:O2S5N!tB$!w5+!zd/!s+/!wM%5!$X497!$WG2S5OO2!s\=JQ1z!sW3P!xQ%!sY8?!sM,QO1S5RO2S5SO3Q!s'+!#u='!x^gL!s~%3qQ5N!s}3!w[:<O6!$45&!#GxX!s+$8i2m4__x!s:%mi2n4__p!$3H$ni2o4__p!#Y/$oi2p4__p!sv%pi2q4__p!s~%qi2r4__p!t-%r!#8@EFf6Q1Hf4Q1RQ1Rf5!$KV%q!#>V,GQ23f2O2f8!#:b+vf2!}Q$f5O2f:O!#~r$Rf8Q1@O2f4!sO'f7f8O2f=!sG$f7Q1v!$3c$!s%+5OQ5PO2Q5R!s'/!tI%!sx$7!s7$!sl$A!#IZ7!s+;!$4'=!s+$m!s+$n!s+$o!s+$p!s+$q!s+$rf0Q3xQ1Hf\Q1PO2Q1|Q24!tb$Tf\O2!#>;$\!#=A$p,2lo!$a|-xf:fGfIfNf8p,3LOS!s+$CO!#JI$!#eNM!#Ea+!#?]1!#>[+!#?]4!sB,!#?]1!s?,!#zU:T!sH%T!s}7!sB,!s}2!s?,a!#@Z+!#z@/U!sH%U!s}'!#@YEP!#@Y9R!#@Y0!{,'!$'V8!#>}91O2!$J_/!s2>!sh44?!saGO4S5T!#my|5G!#>t%UQ3qQ5H!#9,A4O6S5V!#:X[!s|:5O6S5W!#:vAHQ3nQ5U!#@X4!s{:6O6S5X!#6DO!#j_$o!#5d$!y/4!zc$4Xf1O2S5Y!#Vu$Ff4Q!#y[,S!zt%f6!#3H?!#30/!~|&!{E&^!{E%^Q1rO2f^!s;%<f8!#VU;!~NOQ1X!|N-!}12!s?,!#z#6V!sD%V!s]4!s?,a!}f2Q1XfW!sD%W!#yj'!}dERO3S5Z!}g8TO3S5[!}jF!|?\5V!zCG!|H&UQ5J!$5/,!#c'}GQ!#xJ&!}W-W!{i/!{Npf!w{$1Q1RQ4X!#=W%S5\!xe,!{R$W!$J@$f4!{VXHf`!y'$!#;N%`O2f`!{T%>!{Tc!zY'!z;,!zY$g01A;!%#s&FuQ1YfX!%%l$Q!#rm$!#rX-4sf!tk$HfYQ!#rC-!$w}J!$yM>S5]fZ!t'%Z!%,o~!s%%6Q5Q!tZ=!s$KS5^O!#ti'!w3$!#td&4vfX!uC%XQ!#tN~!#tN~!#tNj!#rK'3N!#sb'!s:&|Q!$f%,!sN,L!s:6MO3!#t/05Q1pO1O2!#t1%_!#X{1!#uz64x!tR8!#us+!t>-!$fE+4}Q!t+4!#tWI4Q!#t00!#@v0!#s~9f4Q!#t$~!#t$'5HQ3eQ!#sW~!#r]$3qQ!$`dO!#s0N!t`WI!t`U!#[pL!#t=bc!tq$]!#[{%!$d;O!sa%^!#le'!$`L+!#t1h2Q!#sx35<!$58+!#sc%!#;S'3!#sz%`!#t90`!#RZ,!$^K&c!#iH+]!#R:$Hf4Q!#6['!#Q8O!#t+$p,2Fup+01@!#t/$fiO8!#<+9!#t1~!#t1~!#t1@Q!#t+E!#E#-5[Q4>Q!#r\U!w~$g01C3!#;8+!x$%e!tGN!#F08!$>Dx4T!$$YY4T!#FZ9!$>cT5YQ5\!$>G<!#C{&!$>GTO7!#C{+!#v\x!sF$lf7f0f2!t<&!sT$!#s]$Q3xf0n0!s]&!ss10!ss1!sF+li2s3H!#vR%s!$<q$n21!sU'121!ss/!s+$k!sL%i2t1x!tu-12112t!sQ+Q3}eO4i2u2F!~\%ui2v1!}_%vi2w2_H!sO$wi2x4SPAB!s4$x!tP21!tP/212v!{Z$!$J95?!$dp-?!%Bq$ei2y3FL!xo%yi2z3FL!y&%z!t5'0!t560!to${3FL!#br${!sS+1!sS;|3FL!#cU$|!sS?!uq%}2KP!sR$}i2~3FIN!s3$~i301apB0130o").
Qed.

Lemma uc_tail : forall (withwin : bool) Wd RNG s LB pw ms,
  (if withwin then LB = HB pw Wd 32768 :: LBN else LB = LBN /\ Wd = 0) ->
  UEND Wd RNG s LB ms ->
  implMA RNG (free_all afree_M (if withwin then [pw; ps] else [ps])) s uc_final ms.
Proof.
  intros withwin Wd RNG s LB pw ms SHW (site & rcode & st & v & m & x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & -> & RC & INV).
  pose proof INV as (AH & IO & AV & MD & EM & ST & MI & FRM & PFA & OK & RS & FP & SH).
  destruct (uc_shape_facts AI L Fu F1 S ps LB0 Wd RNG _ LB m AH SH)
    as (SUB & FIN & FNI & SIN & SNI & WIN).
  pose proof uspa_facts as (SPAB & SPA32).
  pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. atop_facts.
  pose proof (ablk_lin _ _ FUB) as (FL1 & FL2 & FL3 & FL4). pose proof (ablk_lin _ _ F1B) as (GL1 & GL2 & GL3 & GL4).
  pose proof (ablk_lin _ _ SBK) as (SL1 & SL2 & SL3 & SL4). unfold AIMG_HI in FL1, GL1, SL1.
  assert (F1IN' : In (FB1 F1) LB) by (apply SUB; exact F1IN).
  assert (SEPF : F1 + 64 <= Fu \/ Fu + 256 <= F1).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (FB2 Fu) (FB1 F1) AH FIN F1IN' ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  assert (SEPSG : S + 7176 <= F1 \/ F1 + 64 <= S).
  { pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB ps S 7176) (FB1 F1) AH SIN F1IN' ltac:(discriminate)) as X. cbn [ab_addr ab_size] in X. lia. }
  assert (USPA : bv_unsigned (Z_to_bv 64 SPA) = SPA) by (apply unsigned_lit; unfold UC_STACK in LOS; lia).
  assert (RFU : rng RNG Fu 256) by (eapply rng_fp_le; [exact FP| exact RFU0]).
  assert (RSFU : rng RNG SHF 32) by (eapply rng_fp_le; [exact FP| exact RSFU0]).
  assert (RF1 : rng RNG F1 64) by (eapply rng_fp_le; [exact FP| exact RF10]).
  assert (RDLCp : rng RNG DL 8) by (eapply rng_sub'; [eapply rng_fp_le; [exact FP| exact RSTK0]| unfold UC_STACK in LOS; lia]).
  assert (RSDL : rng RNG (Z.shiftr DL 3 + 2147450880) 1) by (eapply rng_fp_le; [exact FP| exact RSDL0]).
  assert (RSSL : rng RNG (Z.shiftr SL 3 + 2147450880) 1) by (eapply rng_fp_le; [exact FP| exact RSSL0]).
  assert (RSTK : rng RNG lo (al_top L - lo)) by (eapply rng_fp_le; [exact FP| exact RSTK0]).
  assert (RFRM : rng RNG SPA 56) by (eapply rng_sub'; [exact RSTK| unfold UC_STACK in LOS; lia]).
  (* [comment removed for export] *)
  assert (RSLCp : rng RNG SL 8) by (eapply rng_sub'; [exact RSTK| unfold UC_STACK in LOS; lia]).
  assert (SLRp : SL mod 8 = 0 /\ SPA + 56 <= SL /\ SL + 8 <= 2^47) by (rewrite ESL; unfold UC_STACK in LOS; Z.div_mod_to_equations; lia).
  unfold uc_emem, inf_emem in EM. cbn [ucx icx_of c_p c_q c_n c_ob c_osz c_w] in EM.
  destruct EM as (STRM & ISTC & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10).
  destruct FRM as (FRA & FRB & STG & FH & FFL & FSH & DLC & SLC & SHD & SHS & UC).
  destruct (f8arr_blob _ _ _ _ E7) as (obr & OBB).
  pose proof AV as (RG2 & _). unfold IDefs.RNG in RG2. cbn [ucx icx_of c_n c_osz] in RG2. destruct RG2 as (G1 & G2 & G3 & G4 & _).
  pose proof (mode_range _ _ _ _ AV) as MR.
  (* [comment removed for export] *)
  eapply implMA_evtF.
  { eapply (uc_exit gp tp sp FR fc D F1 Fu S lo SPA RNG SL ESL FU256 FUB RFU RSFU RSDL RSSL RFRM ltac:(unfold UC_STACK in LOS; lia)
                    ltac:(unfold UC_STACK in LOS; lia) SP16 RSLCp RDLCp);
      [exact MI| exact FRA| exact STRM| exact DLC| exact SLC| exact SHD| exact SHS| exact RC]. }
  cbv beta. intros ms1 (m1 & slv & dlv & y11 & y12 & q27 & -> & MU1 & WM1 & MI1 & DLC1 & SLC1).
  (* [comment removed for export] *)
  pose proof LOS as LOS'. unfold UC_STACK in LOS'.
  assert (FW1 : Forall wclr [(DL, DL + 8); (SL, SL + 8)]).
  { constructor; [apply wclr_high; lia|]. constructor; [apply wclr_high; lia (* [comment removed for export] *)| constructor]. }
  assert (AH1 : AHEAP AI L RNG (aps_m s) LB m1).
  { eapply (AI_frame AI _ _ _ _ m m1 _ AH MU1 WM1).
    constructor; [cbn [fst snd]; apply acr_stack; lia|].
    constructor; [cbn [fst snd]; apply acr_stack; lia (* [comment removed for export] *)| constructor]. }
  assert (IO1 : inf_objs AI RNG LB (ucx S D n Wd st) Fu Zs payload m1) by exact (inf_objs_wclr AI L Fu F1 payload _ RNG _ LB _ m m1 AH IO MU1 WM1 FW1).
  assert (SHBND : KLS <= SHF /\ SHF + 32 <= 0x10007fff8000).
  { rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold KLS. Z.div_mod_to_equations. lia. }
  assert (STRM1 := STRM). eapply rw_cells_transport in STRM1; [| exact MU1| exact WM1| rewrite strm_cells_size; cbn [disjoint_from]; repeat split; try exact I; lia].
  assert (ISTC1 := ISTC). eapply rw_cells_transport in ISTC1; [| exact MU1| exact WM1| rewrite istate_cells_size; cbn [disjoint_from]; repeat split; try exact I; lia].
  assert (ST1 : stk bsegs m1 lo SPA) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn [disjoint_from]; repeat split; try exact I; lia]).
  assert (STG1 : stk bsegs m1 (SPA + 56) (SP + -104)) by (eapply stk_transport_disjoint; [exact STG| exact MU1| exact WM1| cbn [disjoint_from]; repeat split; try exact I; lia]).
  assert (FRA1 := FRA). eapply rw_cells_transport in FRA1; [| exact MU1| exact WM1| unfold UFRA; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FRB1 := FRB). eapply rw_cells_transport in FRB1; [| exact MU1| exact WM1| unfold UFRB; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FH1 := FH). eapply rw_cells_transport in FH1; [| exact MU1| exact WM1| unfold UFHD; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FFL1 := FFL). eapply rw_cells_transport in FFL1; [| exact MU1| exact WM1| cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (FSH1 : rw_cells bsegs m1 SHF UFSH) by (eapply rw_cells_transport_band; [exact FSH| exact MU1| exact WM1| exact FW1| lia| unfold UFSH; cbn [cells_size csize Nat.add]; lia]).
  assert (OBB1 := OBB). eapply rw_cells_transport in OBB1; [| exact MU1| exact WM1| unfold A_OUTBUF; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia].
  assert (PFA1 : magree bsegs UPF m0 m1).
  { eapply magree_trans; [exact PFA|]. eapply magree_mono; [exact (magree_of_munch bsegs _ m m1 MU1 WM1)|].
    intros a [_ NW]. cbn [outside]. split; [intros X; apply NW; exists (DL, DL + 8); split; [right; left; reflexivity| cbn [fst snd]; lia]|].
    split; [intros X; apply NW; exists (SL, SL + 8); split; [right; right; left; reflexivity| cbn [fst snd]; lia]| exact I]. }
  clear STRM ISTC ST STG FRA FRB FH FFL FSH OBB PFA E3 E4 E5 E6 E7 E8 E10 DLC SLC SHD SHS UC.
  (* [comment removed for export] *)
  set (LB' := if withwin then lb_remove ps (lb_remove pw LB) else lb_remove ps LB).
  assert (ELB : LB' = FB2 Fu :: LB0).
  { pose proof (AI_hb_ids AI _ _ _ _ _ AH) as NDI. subst LB'. destruct withwin.
    - subst LB. unfold LBn in *. unfold hb_ids in NDI. cbn [flat_map ab_kind app] in NDI. fold (hb_ids LB0) in NDI.
      apply NoDup_cons_iff in NDI. destruct NDI as [NI1 NDI]. apply NoDup_cons_iff in NDI. destruct NDI as [NI2 _].
      rewrite lb_remove_hd; [rewrite lb_remove_hd; [reflexivity|]|]; unfold hb_ids; cbn [flat_map ab_kind app]; fold (hb_ids LB0); assumption.
    - destruct SHW as [-> _]. unfold LBn in *. unfold hb_ids in NDI. cbn [flat_map ab_kind app] in NDI. fold (hb_ids LB0) in NDI.
      apply NoDup_cons_iff in NDI. destruct NDI as [NI2 _].
      rewrite lb_remove_hd; [reflexivity|]. unfold hb_ids; cbn [flat_map ab_kind app]; fold (hb_ids LB0); assumption. }
  pose proof IO1 as (SHM1 & SSH1 & _).
  eapply implMA_post_evtF.
  { eapply (END withwin) with (Fu := Fu) (S := S) (Wd := Wd) (pw := pw) (ps := ps) (mode := t_mode st) (lo := lo) (LB := LB);
      [exact AH1| exact SHM1| exact SSH1| exact SIN
      | destruct withwin; [subst LB; left; reflexivity| destruct SHW as [_ X]; exact X]
      | exact STRM1| exact ISTC1| exact MR| rewrite USPA; exact ST1| exact LOC| rewrite USPA; unfold END_STACK; lia
      | rewrite USPA; Z.div_mod_to_equations; lia| exact MI1| exact TPE| reflexivity| rewrite USPA; lia
      | destruct withwin; [exact UF1| exact I]| exact UF2| exact RSTK| eapply rng_fp_le; [exact FP| exact RIMG0]| exact OK]. }
  fold LB'. rewrite ELB.
  intros u s' RNG' ms' PE. unfold end_post in PE. rewrite USPA in PE.
  destruct PE as (FPL & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MI2 & ST2 & RS' & CA & AH2 & STRM2).
  (* [comment removed for export] *)
  assert (FIN2 : In (FB2 Fu) (FB2 Fu :: LB0)) by (left; reflexivity).
  unfold client_agree in CA.
  assert (K2 : forall A N, (forall a, A <= a < A + N -> SPA <= a < 2^47 \/ Fu <= a < Fu + 32 \/ Fu + 144 <= a < Fu + 256 \/ SHF <= a < SHF + 32) ->
               forall a, A <= a < A + N -> aclient_addr CI (FB2 Fu :: LB0) SPA a /\ ~ in_ranges [(Zs, Zs + 112)] a).
  { intros A N HK a Ha. apply (uc_keep2_client a FIN2). apply HK. exact Ha. }
  assert (FRA2 : rw_cells bsegs m2 SPA (UFRA sp SL Fu j8 j16)).   (* [U14B] A2: the combined 1.4 UFRA (U2cB_pre) *)
  { eapply rw_cells_magree; [exact CA| exact FRA1|]. apply K2. unfold UFRA; cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (FRB2 : rw_cells bsegs m2 (SP + -104) (UFRB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { eapply rw_cells_magree; [exact CA| exact FRB1|]. apply K2. unfold UFRB; cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (STG2 : stk bsegs m2 (SPA + 56) (SP + -104)).
  { eapply stk_magree; [exact CA| exact STG1|]. intros a Ha. apply (uc_keep2_client a FIN2). left. lia. }
  assert (FH2 : rw_cells bsegs m2 Fu UFHD).
  { eapply rw_cells_magree; [exact CA| exact FH1|]. apply K2. unfold UFHD; cbn [cells_size csize Nat.add]. intros a Ha. right. left. lia. }
  assert (FFL2 : rw_cells bsegs m2 (Fu + 248) [C8 (Z_to_bv 64 FLG)]).
  { eapply rw_cells_magree; [exact CA| exact FFL1|]. apply K2. cbn [cells_size csize Nat.add]. intros a Ha. right. right. left. lia. }
  assert (FSH2 : rw_cells bsegs m2 SHF UFSH).
  { eapply rw_cells_magree; [exact CA| exact FSH1|]. apply K2. unfold UFSH; cbn [cells_size csize Nat.add]. intros a Ha. right. right. right. lia. }
  assert (OBB2 : rw_cells bsegs m2 OB [CB (Z.to_nat 262144) obr]).
  { eapply rw_cells_magree; [exact CA| exact OBB1|]. cbn [cells_size csize Nat.add]. intros a Ha. split.
    - right. left. destruct OBC as (iv & Hiv & I1 & I2). exists iv. split; [exact Hiv| lia].
    - intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[]]. cbn [fst snd] in Hr. unfold A_OUTBUF in *. lia. }
  assert (SLC2 : rw_cells bsegs m2 SL [C8 slv]).   (* [comment removed for export] *)
  { eapply rw_cells_magree; [exact CA| exact SLC1|]. apply K2. cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (DLC2 : rw_cells bsegs m2 DL [C8 dlv]).
  { eapply rw_cells_magree; [exact CA| exact DLC1|]. apply K2. cbn [cells_size csize Nat.add]. intros a Ha. left. lia. }
  assert (PFA2 : magree bsegs UPF m0 m2).
  { eapply magree_trans; [exact PFA1|]. eapply magree_mono; [exact CA|]. intros a [HC _]. split.
    - eapply aclient_addr_weaken; [| | exact HC]; [intros b Hb; right; exact Hb| lia].
    - intros (iv & Hiv & Hr). cbn [In] in Hiv. destruct Hiv as [<-|[]]. cbn [fst snd] in Hr.
      apply (client_outside_blk AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 (FB2 Fu) SP a AH2 FIN2 FNI ltac:(intros b Hb; right; exact Hb) FUB ltac:(lia) HC).
      cbn [ab_addr ab_size]. lia. }
  destruct (AI_fake_flag _ _ _ _ _ 2 Fu 256 AH2 FIN2) as (FLC2 & RG & GB & GTOP & GBL & GCI). rewrite <- EFLG in FLC2, RG, GB, GTOP, GBL, GCI.
  pose proof (ablk_lin _ _ GB) as (GB1 & GB2 & GB3 & GB4). unfold AIMG_HI in GB1.
  assert (GF : FLG + 1 <= Fu \/ Fu + 256 <= FLG).
  { pose proof (GBL (FB2 Fu) FIN2) as X. cbn [ab_addr ab_size] in X. exact X. }
  assert (FP' : fp_le RNG0 RNG') by (eapply fp_le_trans; [exact FP| exact FPL]).
  assert (RFU' : rng RNG' Fu 256) by (eapply rng_fp_le; [exact FP'| exact RFU0]).
  assert (RSFU' : rng RNG' SHF 32) by (eapply rng_fp_le; [exact FP'| exact RSFU0]).
  assert (RSTK' : rng RNG' lo (SP - lo)) by (eapply rng_sub'; [eapply rng_fp_le; [exact FP'| exact RSTK0]| lia]).
  assert (RFRM' : rng RNG' SPA 56) by (eapply rng_sub'; [exact RSTK'| lia]).
  assert (SPT : SP + 16 < KEND) by (unfold KEND; lia).
  (* [comment removed for export] *)
  replace (ret_pc (Z_to_bv 64 577448)) with (Z_to_bv 64 577448) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  eapply evtF_cut.
  { eapply (uc_sel ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc F1 Fu FLG lo SPA RNG' SL ESL LOS LOC SP16 SPT ESPA RSTK' RFRM' FU256 FUB RFU' RSFU' GB GF RG). }
  cbv beta. intros ms3 (av & z11 & ->).
  eapply evtF_mono.
  { eapply (uc_epi ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc F1 Fu FLG lo SPA RNG' SL ESL LOS LOC SP16 SPT ESPA RSTK' RFRM' FU256 FUB RFU' RSFU' GB GF RG);
      [exact ST2| exact STG2| exact MI2| exact FRA2| exact FRB2| exact FH2| exact FFL2| exact FLC2| exact FSH2]. }
  cbv beta. intros ms4 (mp & m4 & q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & q28 & q29 & q30 & q31 & -> & MUp & WMp & MIp & MU4 & WM4 & MI4 & ST4 & FLC4).
  (* [comment removed for export] *)
  assert (F8 : Fu mod 8 = 0) by (Z.div_mod_to_equations; lia).
  assert (AHp : AHEAP AI L RNG' (aps_m s') (FB2 Fu :: LB0) mp).
  { eapply (AI_frame AI _ _ _ _ m2 mp _ AH2 MUp WMp).
    constructor; [cbn [fst snd]; apply (acr_fake_sh AI _ 2 Fu 256 Fu 32); [exact FIN2| exact F8| lia| lia| lia]|].
    constructor; [cbn [fst snd]; eapply (acr_fake AI _ 2 Fu 256); [exact FIN2| lia| lia]| constructor]. }
  assert (EQ4 : m4 = write_to_mem mp (wa FLG) [Z_to_bv 8 0]).
  { apply uc_mem_eq_single; [lia| lia| exact MU4|]. apply uc_byte_of_c1; [exact FLC4| lia]. }
  assert (AH4 : AHEAP AI L RNG' (aps_m s') LB0 m4).
  { rewrite EQ4, EFLG. apply (AI_fake_release L RNG' (aps_m s') LB0 mp 2 Fu 256 AHp). }
  assert (PFA4 : magree bsegs UPF m0 m4).
  { eapply magree_trans; [exact PFA2|]. eapply magree_trans.
    - eapply magree_mono; [exact (magree_of_munch bsegs _ m2 mp MUp WMp)|]. intros a [HC _]. cbn [outside].
      split; [apply (client_outside_fsh AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 2 Fu 256 SP a AH2 FIN2 FNI ltac:(intros b Hb; right; exact Hb) LBH FUB F8
                       ltac:(reflexivity) ltac:(lia) ltac:(lia) HC)|].
      split; [| exact I].
      pose proof (client_outside_blk AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 (FB2 Fu) SP a AH2 FIN2 FNI ltac:(intros b Hb; right; exact Hb) FUB ltac:(lia) HC) as X.
      cbn [ab_addr ab_size] in X. lia.
    - eapply magree_mono; [exact (magree_of_munch bsegs _ mp m4 MU4 WM4)|]. intros a [HC _]. cbn [outside]. split; [| exact I].
      pose proof (client_outside_flag AI L RNG' _ (FB2 Fu :: LB0) LB0 m2 FLG SP a AH2 ltac:(intros b Hb; right; exact Hb) GB GBL GCI ltac:(lia) HC) as X. lia. }
  assert (OBB4 : rw_cells bsegs m4 OB [CB (Z.to_nat 262144) obr]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact OBB2| exact MUp| exact WMp|]| exact MU4| exact WM4|];
      unfold A_OUTBUF, KLS in *; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia. }
  assert (SLC4 : rw_cells bsegs m4 SL [C8 slv]).   (* [comment removed for export] *)
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SLC2| exact MUp| exact WMp|]| exact MU4| exact WM4|];
      unfold KLS in *; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia. }
  assert (DLC4 : rw_cells bsegs m4 DL [C8 dlv]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact DLC2| exact MUp| exact WMp|]| exact MU4| exact WM4|];
      unfold KLS in *; cbn [disjoint_from cells_size csize Nat.add]; repeat split; try exact I; lia. }
  unfold uc_final. split; [exact FP'|].
  exists av, q5, q6, q7, q11, q12, q13, q14, q15, q16, q17, q28, q29, q30, q31, m4.
  split; [reflexivity|]. split; [exact MI4|]. split; [exact ST4|]. split; [rewrite RS'; exact RS|]. split; [exact AH4|]. split; [exact PFA4|].
  split; [exists obr; exact OBB4|]. split; [exists slv; exact SLC4| exists dlv; exact DLC4].
Qed.
End Tail.
End CANSEC1.
