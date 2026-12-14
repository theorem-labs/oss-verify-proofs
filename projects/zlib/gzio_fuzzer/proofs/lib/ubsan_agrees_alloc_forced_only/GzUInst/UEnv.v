(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface CeilWin.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Layout Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UEnv () := KReplay.lz_vm "##O+I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only7GzUInst4UEnv;WithCeiling3gcl00I9!t4h6Gz!t3$GzSt3GSt00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00C!w-~ling7gclientC56Stdlib6ZArith6BinInt1Z2le!v$>Z01!s`<3add!uS,4Init5Logic2or00!s@83and00C!wc@;bv_unsigned!v<~!v<$4cl_B!u:9ex00C!z]jM!s9$<!s,%Blocks5blockC4!vz&5Lists4List2In!um~!um$5cl_LB!uT~8blk_addr!t2~!t2$size!|Q~!|Q&staticK!{R;1!s@29Datatypes4list02I!xU'9micromega:ZM!s1';!|f%!u0$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!vRC1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!#;}G1!tdD3Op203K!v?A!y}=6option!x{8!vA35!wl<8B!sJ&C!{a@CZ!sT$Checker_sound!#3U8eq!{a?bool!#@H-!sF81!#:o9q!z+8!tt-=!tt0C!{m<4fi!u5;or!#3'3!#<>+1!s@83a!zgJ6!yqE1!#@Y?2!#:+i7!#9}$U:R!s/%Rep:RSSP_GUARD!t3}6RERRNO!t/}4RCTX!t,}5RLIBC!t-j1U6Z_drep8RELRO_HI!t#zLO!t#mLayout;GLOBALS_TOP!t&s<STATIC_SPLIT".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | unfold GLOBALS_TOP, STATIC_SPLIT in *; std_lia__
  | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window, GLOBALS_TOP, STATIC_SPLIT in *; std_lia__].

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* ------------------------------------------------------------------------- *)
(* Definitions                                                               *)
(* ------------------------------------------------------------------------- *)

(** The caller's resources: its blocks, and the bound below which its frame lies (the auxiliary vector's). *)
Record gcl := mkGCl { cl_LB : list block; cl_B : Z }.

Definition oblock (o : gptr * Z) : block := (fst (fst o), snd (fst o), snd o).
Definition oblocks (O : list (gptr * Z)) : list block := map oblock O.

Definition genv (c : gcl) (s : GSt) (m : mem) (O : list (gptr * Z)) (sp tp : word) (lo : Z) : Prop :=
  RHEAP (gs_p s) (oblocks O ++ cl_LB c) m
  /\ relro_clean m
  /\ rauxv_ok m (cl_B c) /\ bv_unsigned sp <= cl_B c /\ cl_B c < 2 ^ 62
  /\ stk usegs m lo (bv_unsigned sp) /\ lo <= bv_unsigned sp /\ alloc_ceiling <= lo /\ GLOBALS_TOP <= lo
  /\ (exists errv : word, rw_cells usegs m (errno_addr tp) [C4 errv]) /\ tp = wz RATP
  /\ mem_inv usegs m /\ gfd_ok s
  (* G4 (ii): the plain inflate walk's SP47 *)
  /\ bv_unsigned sp <= 2 ^ 47.

(** The statics a caller owns: the image's writable window but mallocng's and libc's cells, errno, the stack
    guard and its GOT slot, and RELRO; [A, A + n) as an interval of them. *)
Definition gstatic (A n : Z) : Prop :=
  STATIC_SPLIT <= A /\ A + n <= GLOBALS_TOP /\ (A + n <= RELRO_LO \/ RELRO_HI <= A)
  /\ (A + n <= RMallocRep.RLIBC \/ RCTX + 928 <= A) /\ (A + n <= RERRNO \/ RERRNO + 4 <= A)
  /\ (A + n <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) /\ (A + n <= RGOT_SSP \/ RGOT_SSP + 8 <= A).

Definition gclient (c : gcl) (s : GSt) (sp : word) (A n : Z) : Prop :=
  (bv_unsigned sp <= A /\ A + n <= cl_B c)
  \/ (exists b, In b (cl_LB c) /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b)
  \/ gstatic A n.

(** The bytes a call keeps for its caller. *)
Definition gkept (c : gcl) (sp a : Z) : Prop := sp <= a \/ in_block (cl_LB c) a \/ gstatic a 1.

Definition gframe (c : gcl) (s s' : GSt) (m m' : mem) (sp : word) (X : list (Z * Z)) : Prop :=
  (forall a, 0 <= a < 2 ^ 64 -> gkept c (bv_unsigned sp) a -> outside X a ->
     m' (wa a) = m (wa a) /\ (wview usegs m (wa a) <> None -> wview usegs m' (wa a) <> None))
  /\ ps_so (gs_p s') = ps_so (gs_p s) /\ ps_fa (gs_p s') = ps_fa (gs_p s)
  /\ ghost_keep s s'.

(* ------------------------------------------------------------------------- *)
(* Facts about the definitions                                               *)
(* ------------------------------------------------------------------------- *)

Lemma fp_of_oblocks : forall O iv, In iv (fp_of gaddr O) ->
  exists b, In b (oblocks O) /\ iv = (blk_addr b, blk_addr b + blk_size b).
Proof.
  intros O iv H. unfold fp_of, oblocks in *. apply in_map_iff in H as ([[bp A] n] & <- & HIn).
  exists (oblock ((bp, A), n)). split; [apply in_map; exact HIn| reflexivity].
Qed.

Lemma genv_RHEAP : forall c s m O sp tp lo, genv c s m O sp tp lo -> RHEAP (gs_p s) (oblocks O ++ cl_LB c) m.
Proof. intros c s m O sp tp lo H. exact (proj1 H). Qed.

(** Every block the heap holds (the gz layer's and the caller's) lies below the stack and outside the image. *)
Lemma genv_block : forall c s m O sp tp lo b, genv c s m O sp tp lo -> In b (oblocks O ++ cl_LB c) ->
  0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= lo
  /\ (blk_addr b + blk_size b <= 0x10000 \/ GLOBALS_TOP <= blk_addr b).
Proof.
  intros c s m O sp tp lo b (HP & _ & _ & _ & _ & _ & _ & LOC & _) Hb.
  destruct (RHEAP_block_range_proof _ _ _ _ HP Hb) as (H1 & _ & H3 & H4 & H5). lia.
Qed.

Lemma genv_owned_below : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  Forall (fun iv => snd iv <= lo) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & H & _). exact H.
Qed.

(** A kept byte below [sp] lies below [lo]. *)
Lemma gkept_below : forall c s m O sp tp lo a, genv c s m O sp tp lo -> gkept c (bv_unsigned sp) a ->
  a < bv_unsigned sp -> a < lo.
Proof.
  intros c s m O sp tp lo a E [H|[(b & Hb & Ha)|H]] Hlt; [lia| |].
  - destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H & _). lia.
  - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

(** What [outside] says, pointwise. *)
Lemma outside_nil : forall a, outside [] a.
Proof. intros a. exact I. Qed.

Lemma outside_one : forall lo hi a, outside [(lo, hi)] a <-> ~ (lo <= a < hi).
Proof. intros lo hi a. cbn. tauto. Qed.

(* ------------------------------------------------------------------------- *)
(* Frame laws                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma g_frame_refl : law_frame_refl gframe.
Proof.
  intros c s m sp X. split; [intros a _ _ _; split; [reflexivity| exact (fun H => H)]|].
  split; [reflexivity|]. split; [reflexivity| apply ghost_keep_refl].
Qed.

Lemma g_frame_trans : law_frame_trans gframe.
Proof.
  intros c s1 s2 s3 m1 m2 m3 sp X (F1 & S1 & A1 & G1) (F2 & S2 & A2 & G2).
  split; [| split; [congruence| split; [congruence| eapply ghost_keep_trans; eassumption]]].
  intros a Ha Hk Ho. destruct (F1 a Ha Hk Ho) as [E1 W1]. destruct (F2 a Ha Hk Ho) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma g_frame_mono : law_frame_mono gframe.
Proof.
  intros c s s' m m' sp sp' X X' (F & S & A & G) Hsp HX.
  split; [| exact (conj S (conj A G))].
  intros a Ha Hk Ho. apply F; [exact Ha| | apply HX; exact Ho].
  destruct Hk as [H|H]; [left; lia| right; exact H].
Qed.

Lemma g_frame_above : law_frame_above gframe.
Proof.
  intros c s s' m m' sp X x (F & _) Hsp Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) ltac:(left; exact Hsp) Ho) as [E _].
  rewrite wa_unsigned_id in E. exact E.
Qed.

(** [law_frame_local] for writes above the caller's blocks and statics (the corrected form). *)
Lemma g_frame_local_env : forall c s m m' sp X lo', munch [(lo', bv_unsigned sp)] m m' -> wmono usegs m m' ->
  (exists O tp lo, genv c s m O sp tp lo /\ lo <= lo') -> gframe c s s m m' sp X.
Proof.
  intros c s m m' sp X lo' MU WM (O & tp & lo & E & Hlo).
  split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
  intros a Ha Hk Ho. split.
  - apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I].
    intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk H2). lia.
  - apply WM.
Qed.

Lemma g_rd_frame : law_rd_frame gframe rd_eof.
Proof. intros c s s' m m' sp X fd (_ & _ & _ & G & _) H. exact (G fd H). Qed.

Lemma g_wr_frame : law_wr_frame gframe wr_ok.
Proof. intros c s s' m m' sp X fd (_ & _ & _ & _ & G) H. exact (G fd H). Qed.

(* ------------------------------------------------------------------------- *)
(* Client laws                                                               *)
(* ------------------------------------------------------------------------- *)

Lemma g_client_frame : law_client_frame gframe gclient.
Proof. intros c s s' m m' sp X E n _ H. exact H. Qed.

Lemma gclient_kept : forall c s sp E n x, gclient c s sp E n -> E <= x < E + n -> gkept c (bv_unsigned sp) x.
Proof.
  intros c s sp E n x [[H1 H2]|[(b & Hb & H1 & H2)|H]] Hx.
  - left. lia.
  - right; left. exists b. split; [exact Hb| lia].
  - right; right. unfold gstatic in *. lia.
Qed.

Lemma g_client_keep : law_client_keep gframe gclient.
Proof.
  intros c s s' m m' sp X E n x (F & _) Hc Hx Ho.
  pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. cbn in R.
  destruct (F (bv_unsigned x) ltac:(lia) (gclient_kept c s sp E n _ Hc Hx) Ho) as [Ex _].
  rewrite wa_unsigned_id in Ex. exact Ex.
Qed.

Lemma g_client_stack : law_client_stack genv gclient.
Proof.
  intros c s m O sp tp lo E n Henv [[H1 H2]|[(b & Hb & H1 & H2)|H]].
  - right. exact H1.
  - left. destruct (genv_block c s m O sp tp lo b Henv ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & H & _).
    lia.
  - left. destruct Henv as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

Lemma g_client_laws : client_laws genv gframe gclient.
Proof. split; [exact g_client_frame| split; [exact g_client_keep| exact g_client_stack]]. Qed.

Lemma g_client_sp : law_client_sp gclient.
Proof.
  intros c s sp sp' E n H Hsp.
  destruct H as [[H1 H2]|H]; [left; split; lia| right; exact H].
Qed.

(** HarnessPro's [L_cmono], [L_csub], [L_cframe], [L_fclient]. *)
Lemma g_cmono : forall c s sp sp' a n, gclient c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> gclient c s sp' a n.
Proof. intros. eapply g_client_sp; eassumption. Qed.

Lemma g_csub : forall c s sp a n a' n',
  gclient c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> gclient c s sp a' n'.
Proof.
  ltac2:(KReplay.run1z (kr_t_UEnv ()) [] "#$APp%1p%2p'2g0000g001Vg002og003Rg0040S10Q!s%1g004US11O1O1S12O1S13O!s4$O1S14O1g005:S15Q!s%'g005XS16f6f5f4f3f2O5g007@S17f4f2O2Q17g007\S18!s5,8:S19f4f3O2Q19f6f5O2O2g008WS1:g0091S1;!sR%9LS1<Q14f8O2f7!sh$Q19f7f6!sX$:6S1=f:O1O!t+$:g00;[S1>g00<5S1?Q1?Q1;g00=VS1@Q1?f0g00=mS1Af;O1O3Q!t7'?SS1Bf0O1f8!t4+8f7O2S1CQ19Q!sC%g00A7S1Df0O1O2S1EO2O2O2i201bpB0120!te$B[S1F!ts%O2Q16f;f:f!u`%5f!tB&Q!uN%9O2!t@+CQ1=!te$!s\$!sK-:O2f9!te+9f8O2S1GQ1=f<O1!t0%=f<f;!u$$5S1Hf0!sc,<O2S1If;!sf+<f;O2S1JQ1=f?O1!u$$DCS1K!tB0>O2!sZ-;f:O2S1LQ1=f@!w5+Q1>Q!w''Q!v~&Q1AfAO1O3S1M!sw'!vw%<!st&JQ!vV%S1NO2!vT'Q1F!t3%O2Q!yy-!z#+D]S1Og00E=S1Pg00EiS1Qg00FUS1R!sI%G>S1S!s1&gS1TQ!s%$g00HFS1U!{,%VO1S1WO2S1XQ!s^$Q!sY$!sQ$U!xB%Y!s9'UO2S1ZO3O3g00HeS1[O2Q1OQ1PQ1Q!sd4WO1S1\O2S1]!sB1VO2S1^Q1ZO3S1_O3Q1[!w9$IQS1`Q1PO1O3O3S1ag00J1S1b!s:$g00JQS1c!si$c!uL%JoS1dQ15f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3g00KMS1eQ15O1O4O4S1fg00KkS1g!s:$g00LIS1hg00LmS1i!s;'MXS1jg00N7S1kQ1kg00NWS1lg00O7S1mQ!sQ&Q1jQ!sG$Q!sB%[S1n!tw%PFS1o!s1&iS1p!th$0Q11!w$%qQ!s9$g00QLS1r!s>&O3S1sg00R1S1tQ!sf$!sN%Q1r!sd+1S1uO2S1vQ!s|,r!sA+wO2S1xO3S1yO4g00RXS1zO7S1{g00S8S1|Q1kO1Q1h!u:7Q!uQ9Q!uL$Q1vQ1tQ1qO4Q!sz%}Q!su`y!su$!u;%!{s$~!t$&!s}a!sw%1O2S20!t0$v!u#'21!t$'g00SZS22!t,U!sz&!u{+23!t]Bs!sV$!uQ'S24O7O8!s$%g00T>!sb,lO2S25g00T`f0f2g00URg00UlS26g00VLS27!|F$VlQ!s8$WFf0f2O2Q27O3dg00X!#3@$8f1O3O4S28i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x!#4O$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9!t`$!s%27Q19f1f2O2S29Q19f4f5O2S2:O2S2;Q17f5!sC%<!sR&6f7O2S2=f5O2Q17f3!s6%>!#6]$!se'?!sT&!~q$S2@f7O2O2pB1000!s+8124!s+$5!s+$6!s+$7!s+$8!s+$9f0f=f>Q1=fAO1f;f<!#8i%?O2f7f!u:%:i2:7__arith!ve$:O3i2;2K!vW%;i2<2K!vq%<f1f0O2n20010!s#$12!s/&i2=1H!sK$=f0O1!#9Q=<!#=L+!#9N&!#;`&G!#9N%!#9K08!u~%!sy>=!sy5:!#;?':!t,%!#:O$2A!t&1!#<x$2BQ!#<`$!t,9>!t,5!#<F&L!u$6!sk9?O1O3S2CQ!#;z+Q16f?f>f=!tr$5f0!s\'!#<e1>!uB+>f=!uB+O2!t0,1Q1AfB!tu11O1f?!s`+?!sl%9!s@&Q1Df!#7Z$!#@n%CfBfA!t-$!tV$!s|$3Q1AfD!s|14O1fB!s|+BfA!s|+4!s|%4!s|,!sZ'5O1fC!sZ+C!sf%9!s@&Q1Df5!#?v&6fGfFfE!s~$5!#A9%Bf7O1fE!sf+FfEO2S2D!si&8!si%8!si%g00XQS2E!tK'!{T$HO2!sf-EfDO2S2FQ1=fJ!#A?CK!xj5F!sq%2D!xj2S2GO2S2HQ1F!t3'IO2Q1KQ2HQ2Ig00XkQ1?Q2Gf9g00YE!t6&9Q1A!tX$!t6-9!ui,2F!u`&9!u`%9!w#'f5!#4J6aQ!#?f%Q1fQ!#>f%!#:#;{!#:IC!#;jgo!#9p&~O3S2J!#;mI!#;5+Q!#;09!#:[H!t?+!#:X+Q25Q28!#9L$!#9@$!#97$!#9/$!#9#$!#8w$!#8o$!#8g$!#8_;2;Q!#89$2=Q19f2!#L~$Q!#8-$!#7}$2@!#8v$7!yH'!#7{_GfHQ1Df:O1fEfFQ1B!s1$AfC!#7x$!#7m%4O4O3O!uK%;!#7gB!#7b$i2>2H!#Lw$>!sRC!{\%!sL%i2?1x!sQ112?!sQ+!#8a$F!#72%!}U,I!#8I-=f>!}E92CQ!#7^-S2KQ2B!sn%!s1$!{m7!s%5!#Im:!s%+\O1S2LO1S2MO1S2NO1S2OO2!sW02NO2Q!#Jq$Q1[O2S2P!t$<2OO1S2QO2S2R!sk1MO2S2S!sn1T!sn&!s/+!sw+!sd3LO2S2U!sd1V!s[=]!sP1W!sP=X!sP1X!sP7!#Lm&S2Y!u#'P!u03!s/,!te'!tD5!vD,QO1O2S2Z!tT-Y!tT-[!tT4!sP+^!sP1\!t_N!st6]!st1]!sY'!tO'!ugQ!se+!vd'!tmG!td52U!td1^!t-=!tmG!se5[!tmN!se,W!se4Y!seX!v;F!v26S!v21_!t-F!tm>!se>!v;G!se5!yPP!se>X!tLO!z7>Y!seX[!tLX!y/P!se>!ur5Y!sA4W!se4_!t14P!sn4[!seXY!se4]!tLXX!seXY!se=^!tLO[!seX!ur5W!tLXX!seXY!seFT!tLF[!seX!xf>!tLPX!seX!xf>V!tLO[!seX!xf>!tLPX!seR!#e%+!s$~!s$~!s$~!s$~!s$s!#Q=+!#ix+!#iY/8O2f4!s2&<O2O4f2!sF0:O2f6Q!#it,f1!sl69!#Rf$!sL'f3!sD0;O2f7!sj/O4!#RrC!#d<E!#iP1u!#F@$`!#iH,wO1S2aO2O3S2b!#g=f2`!#f6/!#SBC!#gA[2`!t1'!sjXb!#gU/!sj:g00Y`S2c!t-\!#j1&!wtBx!uG0!uI=!tX^!xs+!#o&'2dO2S2e!tpI!y`/3O2g00ZDS2f!#pj$ZgS2g!#}z1!#pY%2d!#}o&!#}w'2h!z,%i!uk~!uk32!{`%j!ucN2jQ!uV$Q2g!sf$S2k!u-%l!u-~!u-00!}h+m!u-Om!u--3O1S2nO2S2oO3S2p!u14!tr\!t2,!x_/!s%20!s/-0Q2a!xz3!y03qO2S2r!ucOrQ!uP%s!uP2!s$/!#`+E!s@;4!xKo!#7;%!~rO!#6F'!y}q!#bN%!~ZI!}_%!tX~tQ!}OJ!}1%!tX~tQ!|yJ!|X%!tX0!tA]!{WI!{I%!tA-!s$0!#gTci2@4__x!s:%@i2A4__x!sB%Ai2B4__x9!s4$Bi2C5__x1!#da$Ci2D!s5$!#vx$Di2E!s5$!#d4$E!u]$!s%D7Q!#z=$:f;!#e-$7f;f!#qQ'f2!$1G$!#ea$9f<f=O2S2t!#zC$;Q1:!sh$tf6!sa%7f<!#r6'!sA'!$6%+9Q2hO2!sI6!#w0,Q2k!sI8!$3l,Q2n!sI,!sF&Q2q!sG'Q2q!sH$S2u!sK%!s$/!uM&3f4!uM+2:!u4%!t;+:!$9:%f8f4!tV2:!$6`,:!uD%!sI5!ty0k!sI8!$5<&9f<!uD%4!uD/:!uD+2u!s@%!s$/!#m$X!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0f;f<g00[Eg00\jg00^Kg00_jg00aJg00bcg00d<f9f:g00eXf5f7f1O?!#md$Q2BeO3O3i2F1K!zC$Ff0O1!#lb,211000!s'$!#ld+!sF9i2G2H!|N%Gi2H2H!{=%Hi2I2H!{X%I!sj%i2J2n'!s2$Ji2K2a!s2%Ki2L1n!s1$Li2M1a!s1$Mi2N2sp!s2$Ni2O1s!s1$Oi2P1c!s1$Po").
Qed.

Lemma g_cframe : forall c s m O sp sp' tp lo a n,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  gclient c s sp' a n.
Proof.
  intros c s m O sp sp' tp lo a n (_ & _ & _ & SPB & _) H1 H2 H3. left. lia.
Qed.

Lemma g_fclient : forall c s s' m m' sp X a n,
  gframe c s s' m m' sp X -> gclient c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ gclient c s' sp a n.
Proof.
  intros c s s' m m' sp X a n Hf Hc Ho. split; [| exact Hc].
  intros x Hx. exact (g_client_keep c s s' m m' sp X a n x Hf Hc Hx (Ho _ Hx)).
Qed.

(** [L_fdrop], corrected: a written interval of the caller's stack between [lo] and [sp] is no client byte. *)
Lemma g_fdrop_env : forall c s s' m m' sp X,
  gframe c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, genv c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  gframe c s s' m m' sp [].
Proof.
  intros c s s' m m' sp X (F & R) (s0 & m0 & O & sp0 & tp & lo & E & HX).
  split; [| exact R]. intros a Ha Hk _. apply F; [exact Ha| exact Hk|].
  assert (Ha' : bv_unsigned sp <= a \/ a < lo).
  { destruct Hk as [Hk|[(b & Hb & Hab)|Hs]]; [left; exact Hk| right| right].
    - destruct (genv_block c s0 m0 O sp0 tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _). lia.
    - destruct E as (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold gstatic, GLOBALS_TOP in *. lia. }
  clear - HX Ha'. induction X as [|[l h] X IH]; [exact I|].
  inversion HX as [|? ? Hlh HX']; subst. cbn [fst snd] in Hlh. cbn. split; [lia| apply IH; exact HX'].
Qed.

(* ------------------------------------------------------------------------- *)
(* Memory facts                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma usegs_w_r : forallb (fun seg => negb (seg_writable seg) || seg_readable seg) usegs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma find_segment_in_g : forall segs a n seg, find_segment segs a n = Some seg -> In seg segs.
Proof.
  induction segs as [|s0 segs IH]; intros a n seg H; cbn in H; [discriminate|].
  destruct (_ && _); [injection H as <-; left; reflexivity| right; eapply IH; eassumption].
Qed.

Lemma wview_mrd_g : forall (m : mem) a, wview usegs m a <> None -> exists b, mrd usegs m a = Some b.
Proof.
  intros m a H. unfold wview, mrd in *. destruct (m a) as [b|]; [exists b; reflexivity|].
  unfold seg_rom, memory_read.
  destruct (find_segment usegs (bv_unsigned a) 1) as [seg|] eqn:FS; [| contradiction].
  change (Z.of_N 1) with 1. rewrite FS.
  pose proof (find_segment_in_g _ _ _ _ FS) as IN.
  pose proof usegs_w_r as W. rewrite forallb_forall in W. specialize (W seg IN).
  destruct (seg_writable seg) eqn:SW; [| contradiction]. cbn in W. rewrite W.
  change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes].
  destruct (segment_byte_at _ _) as [b|]; [| contradiction]. exists b. reflexivity.
Qed.

Lemma stk_wmono_g : forall (m m' : mem) lo hi, stk usegs m lo hi -> wmono usegs m m' -> stk usegs m' lo hi.
Proof.
  intros m m' lo hi (H0 & H1 & H) W. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [Hw _]. pose proof (W _ Hw) as Hw'. split; [exact Hw'| exact (wview_mrd_g m' _ Hw')].
Qed.

Lemma outside_of_forall : forall W a, (forall iv, In iv W -> ~ (fst iv <= a < snd iv)) -> outside W a.
Proof.
  induction W as [|[l h] W IH]; intros a H; [exact I|]. cbn. split.
  - exact (H (l, h) (or_introl eq_refl)).
  - apply IH. intros iv Hiv. apply H. right. exact Hiv.
Qed.

(** The gz layer's blocks and the caller's are apart. *)
Lemma genv_sep : forall c s m O sp tp lo b1 b2, genv c s m O sp tp lo -> In b1 (oblocks O) -> In b2 (cl_LB c) ->
  blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1.
Proof.
  intros c s m O sp tp lo b1 b2 E H1 H2. pose proof (genv_RHEAP _ _ _ _ _ _ _ E) as HP.
  apply (RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; left; exact H1| apply in_or_app; right; exact H2|].
  pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as ND. rewrite map_app in ND.
  intros Eq. revert ND. apply (in_map blk_id) in H1, H2. rewrite Eq in H1. clear - H1 H2.
  induction (map blk_id (oblocks O)) as [|x l IH]; [contradiction|]. cbn [app]. intros ND.
  inversion ND as [|? ? NI ND']; subst.
  destruct H1 as [->|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH H1 ND')].
Qed.

(** What [genv] reads besides the heap and the stack: the auxiliary vector at or above [cl_B c], its cell, RELRO,
    errno. *)
Definition genv_cell (c : gcl) (a : Z) : Prop :=
  cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI \/ RERRNO <= a < RERRNO + 4.

Lemma genv_munch : forall c s m m' O sp sp' tp lo W,
  genv c s m O sp tp lo -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  Forall (rclient_write_ok (oblocks O ++ cl_LB c)) W ->
  (forall a, genv_cell c a -> outside W a) ->
  stk usegs m' lo (bv_unsigned sp') -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= bv_unsigned sp ->
  genv c s m' O sp' tp lo.
Proof.
  intros c s m m' O sp sp' tp lo W
    (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & GFD & SPW)
    MU WM MI' WOK OUT ST' LOSP' SPS'.
  assert (SPB' : bv_unsigned sp' <= cl_B c) by lia.
  assert (AG : forall A n, (forall a, A <= a < A + n -> genv_cell c a) -> agree_on m m' A n).
  { intros A n H x Hx. apply MU. apply OUT. apply H. exact Hx. }
  split; [eapply RHEAP_frame_proof; eassumption|].
  split. { intros a Ha. rewrite (MU a); [apply RC; exact Ha|]. apply OUT. right; right; left. exact Ha. }
  split.
  { destruct AUX as (av & avs_ & arq_ & rnd & C & BA & BR & R).
    exists av, avs_, arq_, rnd.
    split; [eapply rw_cells_agree; [exact C| apply AG; intros a Ha; cbn in Ha; right; left; lia]|].
    split; [eapply bytes_at_agree; [exact BA| apply AG; intros a Ha; left; lia]|].
    split; [eapply bytes_at_agree; [exact BR| apply AG; intros a Ha; left; lia]| exact R]. }
  split; [exact SPB'|]. split; [exact B62|]. split; [exact ST'|]. split; [exact LOSP'|]. split; [exact LOC|].
  split; [exact LOG|].
  split.
  { exists errv. eapply rw_cells_agree; [exact ERR|]. apply AG. intros a Ha. cbn in Ha. rewrite TP in Ha.
    rewrite unsigned_lit in Ha by (unfold RATP; lia). right; right; right. unfold RATP, RERRNO in *. lia. }
  split; [exact TP| split; [exact MI'| split; [exact GFD| lia]]].
Qed.

(** The gz layer's writes: inside its allocations or the free stack. *)
Lemma genv_own : forall c s m m' O sp sp' tp lo,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp' <= bv_unsigned sp ->
  munch ((lo, bv_unsigned sp) :: fp_of gaddr O) m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  genv c s m' O sp' tp lo.
Proof.
  intros c s m m' O sp sp' tp lo E Hsp MU WM MI'.
  pose proof E as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  eapply genv_munch; [exact E| exact MU| exact WM| exact MI'| | | | lia| lia].
  - constructor; [left; cbn [fst]; exact LOC|].
    apply Forall_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). right; right.
    exists b. split; [apply in_or_app; left; exact Hb| cbn [fst snd]; lia].
  - intros a Ha. cbn [outside]. split.
    + unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
    + apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
      destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & K1 & K2).
      unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
  - destruct (stk_split usegs m lo (bv_unsigned sp') (bv_unsigned sp) ST ltac:(lia)) as [ST1 _].
    exact (stk_wmono_g _ _ _ _ ST1 WM).
Qed.

(** A kept byte of the caller is outside the gz layer's writes. *)
Lemma gkept_own : forall c s m O sp tp lo a, genv c s m O sp tp lo -> 0 <= a < 2 ^ 64 ->
  gkept c (bv_unsigned sp) a -> outside ((lo, bv_unsigned sp) :: fp_of gaddr O) a.
Proof.
  intros c s m O sp tp lo a E Ha Hk. cbn [outside]. split.
  - intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk H2). lia.
  - apply outside_of_forall. intros iv Hiv. destruct (fp_of_oblocks O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
    destruct (genv_block c s m O sp tp lo b1 E ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
    pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _).
    destruct Hk as [Hk|[(b2 & Hb2 & Hab)|Hs]].
    + lia.
    + destruct (genv_sep c s m O sp tp lo b1 b2 E Hb1 Hb2); lia.
    + unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Env laws                                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma g_mem_inv : law_mem_inv usegs genv.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _). exact MI. Qed.

(** The ghost's fd facts, as the harness takes them (HarnessCaseR / HarnessEpi's [L_rd_env], [L_wr_env]). *)
Lemma g_rd_env : forall c s m O sp tp lo fd, genv c s m O sp tp lo -> rd_eof s fd.
Proof. intros c s m O sp tp lo fd (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (R & _) & _). exact (R fd). Qed.

Lemma g_wr_env : forall c s m O sp tp lo fd, genv c s m O sp tp lo -> wr_ok s fd.
Proof. intros c s m O sp tp lo fd (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & W) & _). exact (W fd). Qed.

(** G4 (ii): the env's sp is at most 2^47 (the plain inflate walk's SP47). *)
Lemma g_sp47 : forall c s m O sp tp lo, genv c s m O sp tp lo -> bv_unsigned sp <= 2 ^ 47.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPW). exact SPW. Qed.

Lemma g_stk : law_stk usegs genv.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & ST & _). exact ST. Qed.

Lemma g_heap_below : law_heap_below gaddr genv.
Proof. intros c s m O sp tp lo E. exact (genv_owned_below c s m O sp tp lo E). Qed.

Lemma g_stack_sep : law_stack_sep gaddr genv.
Proof.
  intros c s m O sp tp lo E. eapply Forall_impl; [| exact (genv_owned_below c s m O sp tp lo E)].
  intros iv H. left. exact H.
Qed.

Lemma g_perm : law_perm genv.
Proof.
  intros c s m O O' sp tp lo P (HP & REST). split; [| exact REST].
  eapply RHEAP_perm; [exact HP|]. apply Permutation_app_tail. apply Permutation_map. exact P.
Qed.

Lemma g_own_write : law_own_write usegs gaddr genv gframe.
Proof.
  intros c s m m' O sp tp lo E MU WM MI'. pose proof E as (_ & _ & _ & _ & _ & _ & LOSP & _).
  split; [eapply genv_own; [exact E| lia| exact MU| exact WM| exact MI']|].
  split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
  intros a Ha Hk _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact (gkept_own c s m O sp tp lo a E Ha Hk).
Qed.

Lemma g_push : law_push usegs gaddr genv.
Proof. intros c s m m' O sp sp' tp lo E Hsp MU WM MI'. exact (genv_own c s m m' O sp sp' tp lo E Hsp MU WM MI'). Qed.

Lemma g_pop : law_pop usegs genv.
Proof.
  intros c s m O sp sp' tp lo s0 m0 O0 (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & ERR & TP & MI & GFD & _)
    (_ & _ & _ & SPB0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & SPW0) Hsp STK.
  split; [exact HP|]. split; [exact RC|]. split; [exact AUX|]. split; [exact SPB0|]. split; [exact B62|].
  split; [exact (stk_merge usegs m lo (bv_unsigned sp') (bv_unsigned sp) ST STK ltac:(lia))|].
  split; [lia|]. split; [exact LOC|]. split; [exact LOG|]. split; [exact ERR|]. split; [exact TP|].
  split; [exact MI|]. split; [exact GFD| exact SPW0].
Qed.

Lemma g_client_sep : law_client_sep gaddr genv gclient.
Proof.
  intros c s m O sp tp lo E n Henv Hc. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b1 & Hb1 & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b1 Henv ltac:(apply in_or_app; left; exact Hb1)) as (_ & _ & K1 & K2).
  pose proof Henv as (_ & _ & _ & _ & _ & _ & LOSP & _ & LOG & _).
  destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
  - right. lia.
  - destruct (genv_sep c s m O sp tp lo b1 b2 Henv Hb1 Hb2); [right| left]; lia.
  - unfold gstatic, GLOBALS_TOP in *. lia.
Qed.

Lemma g_client_write : law_client_write usegs genv gframe gclient.
Proof.
  intros c s m m' O sp tp lo E n Henv Hc MU WM MI'.
  pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & _).
  split.
  - eapply genv_munch; [exact Henv| exact MU| exact WM| exact MI'| | | exact (stk_wmono_g _ _ _ _ ST WM)| lia| lia].
    + constructor; [| constructor]. unfold rclient_write_ok. cbn [fst snd].
      destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
      * left. lia.
      * right; right. exists b2. split; [apply in_or_app; right; exact Hb2| lia].
      * right; left. unfold gstatic, RMallocRep.RGOT_SSP, RMallocRep.RLIBC in *. lia.
    + intros a Ha. cbn [outside]. split; [| exact I].
      destruct Hc as [[H1 H2]|[(b2 & Hb2 & H1 & H2)|Hs]].
      * unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b2 Henv ltac:(apply in_or_app; right; exact Hb2)) as (_ & _ & K1 & K2).
        unfold genv_cell, RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. lia.
      * unfold genv_cell, gstatic, RAUXV_CELL, RMallocRep.RLIBC, RCTX, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *.
        lia.
  - split; [| split; [reflexivity| split; [reflexivity| apply ghost_keep_refl]]].
    intros a Ha Hk Ho. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. exact Ho.
Qed.

Lemma g_relro : law_relro genv RELRO_LO RELRO_HI.
Proof. intros c s m O sp tp lo (_ & RC & _). exact RC. Qed.

Lemma g_sp_bound : law_sp_bound genv.
Proof. intros c s m O sp tp lo (_ & _ & _ & SPB & B62 & _). lia. Qed.

(** [GzEnvLaws.env_laws], all of it (HarnessTop's [LAWS]). *)
Lemma g_env_laws : env_laws usegs gaddr genv gframe gclient.
Proof.
  exact (conj g_mem_inv (conj g_stk (conj g_stack_sep (conj g_perm (conj g_own_write (conj g_push (conj g_pop
           (conj g_frame_local_env (conj g_frame_refl (conj g_frame_trans (conj g_frame_mono (conj g_frame_above
           (conj g_client_sep g_client_write))))))))))))).
Qed.

(* ------------------------------------------------------------------------- *)
(* After a callee                                                            *)
(* ------------------------------------------------------------------------- *)

(** [genv_munch] where the callee also sets errno. *)
Lemma genv_munch_e : forall c s s' m m' O sp sp' tp lo W,
  genv c s m O sp tp lo -> munch W m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  Forall (rclient_write_ok (oblocks O ++ cl_LB c)) W ->
  (forall a, (cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI) -> outside W a) ->
  stk usegs m' lo (bv_unsigned sp') -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= bv_unsigned sp ->
  (exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]) -> gs_p s' = gs_p s -> ghost_keep s s' ->
  genv c s' m' O sp' tp lo.
Proof.
  intros c s s' m m' O sp sp' tp lo W (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & _ & TP & MI & GFD & SPW)
    MU WM MI' WOK OUT ST' LOSP' SPS' ERR' Ep G.
  assert (SPB' : bv_unsigned sp' <= cl_B c) by lia.
  assert (AG : forall A n, (forall a, A <= a < A + n ->
                 cl_B c <= a \/ RAUXV_CELL <= a < RAUXV_CELL + 8 \/ RELRO_LO <= a < RELRO_HI) -> agree_on m m' A n).
  { intros A n H x Hx. apply MU. apply OUT. apply H. exact Hx. }
  split; [rewrite Ep; eapply RHEAP_frame_proof; eassumption|].
  split. { intros a Ha. rewrite (MU a); [apply RC; exact Ha|]. apply OUT. right; right. exact Ha. }
  split.
  { destruct AUX as (av & avs_ & arq_ & rnd & C & BA & BR & R).
    exists av, avs_, arq_, rnd.
    split; [eapply rw_cells_agree; [exact C| apply AG; intros a Ha; cbn in Ha; right; left; lia]|].
    split; [eapply bytes_at_agree; [exact BA| apply AG; intros a Ha; left; lia]|].
    split; [eapply bytes_at_agree; [exact BR| apply AG; intros a Ha; left; lia]| exact R]. }
  split; [exact SPB'|]. split; [exact B62|]. split; [exact ST'|]. split; [exact LOSP'|]. split; [exact LOC|].
  split; [exact LOG|]. split; [exact ERR'|]. split; [exact TP|]. split; [exact MI'|].
  split; [exact (gfd_ok_keep s s' G GFD)| lia].
Qed.

(** A callee that writes only its frame [sp - k, sp) and errno, and changes no allocator state: [genv] again
    and its caller's frame (musl's syscall wrappers; their contracts' last step). *)
Lemma genv_sys : forall c s s' m m' O sp tp lo k,
  genv c s m O sp tp lo -> lo <= bv_unsigned sp - k -> 0 <= k ->
  munch [(bv_unsigned sp - k, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m' ->
  wmono usegs m m' -> mem_inv usegs m' -> stk usegs m' lo (bv_unsigned sp) ->
  (exists e : word, rw_cells usegs m' (errno_addr tp) [C4 e]) ->
  gs_p s' = gs_p s -> ghost_keep s s' ->
  genv c s' m' O sp tp lo /\ gframe c s s' m m' sp [].
Proof.
  intros c s s' m m' O sp tp lo k E Hk Hk0 MU WM MI' ST' ERR' Ep G.
  pose proof E as (_ & _ & _ & SPB & _ & _ & LOSP & LOC & LOG & _ & TP & _).
  assert (TPv : bv_unsigned tp + -164 = RERRNO) by (rewrite TP, unsigned_lit by (unfold RATP; lia); reflexivity).
  split.
  - eapply genv_munch_e; [exact E| exact MU| exact WM| exact MI'| | | exact ST'| lia| lia| exact ERR'| exact Ep| exact G].
    + constructor; [left; cbn [fst]; lia|]. constructor; [| constructor]. right; left. cbn [fst snd]. rewrite TPv.
      unfold RERRNO, RMallocRep.RLIBC, RCTX, RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
    + intros a Ha. cbn [outside]. rewrite TPv.
      unfold RAUXV_CELL, RELRO_LO, RELRO_HI, RERRNO, GLOBALS_TOP in *. repeat split; lia.
  - split; [| split; [rewrite Ep; reflexivity| split; [rewrite Ep; reflexivity| exact G]]].
    intros a Ha Hk' _. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. cbn [outside]. rewrite TPv.
    split; [| split; [| exact I]].
    + intros [H1 H2]. pose proof (gkept_below c s m O sp tp lo a E Hk' H2). lia.
    + intros [H1 H2]. destruct Hk' as [Hk'|[(b & Hb & Hab)|Hs]].
      * unfold RERRNO, GLOBALS_TOP in *. lia.
      * destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & K2).
        unfold RERRNO, GLOBALS_TOP in *. lia.
      * unfold gstatic in Hs. lia.
Qed.

Lemma g_lo_img : law_lo_img genv GLOBALS_TOP.
Proof. intros c s m O sp tp lo (_ & _ & _ & _ & _ & _ & _ & _ & LOG & _). unfold GLOBALS_TOP in LOG. exact LOG. Qed.

Lemma g_owned_pos : forall c s m O sp tp lo, genv c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (H & _). exact H.
Qed.

(** [law_owned_align]: every owned block is mallocng's, 16-aligned ([rblock_range]). *)
Lemma g_owned_align : law_owned_align gaddr genv.
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst].
  destruct (RHEAP_block_range_proof _ _ _ _ (genv_RHEAP _ _ _ _ _ _ _ E) ltac:(apply in_or_app; left; exact Hb))
    as (_ & H & _). exact H.
Qed.

(** [law_heap_img]: a block lies below the image or above it ([rblock_range]). *)
Lemma g_heap_img : law_heap_img gaddr genv 0x10000 GLOBALS_TOP.
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [fst snd].
  destruct (genv_block c s m O sp tp lo b E ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & K). exact K.
Qed.

(** An owned block lies in its group's region ([rblock_inside]), which starts and ends on a page, ends at or below
    the stack's low bound (alloc_ceiling <= lo), and which mallocng's representation keeps mapped ([rshadow_rep]'s
    [wr_at]). *)
Lemma g_owned_region : forall c s m O sp tp lo b, genv c s m O sp tp lo -> In b (oblocks O) ->
  exists base R, wr_at usegs m base R /\ base <= blk_addr b /\ blk_addr b + blk_size b <= base + R
    /\ 0 <= blk_size b /\ base mod 4096 = 0 /\ R mod 4096 = 0 /\ base + R <= lo /\ 4096 <= base
    /\ (base + R <= 0x10000 \/ GLOBALS_TOP <= base).
Proof.
  intros c s m O sp tp lo b E Hb.
  assert (HbL : In b (oblocks O ++ cl_LB c)) by (apply in_or_app; left; exact Hb).
  pose proof E as (_ & _ & _ & _ & _ & _ & _ & LOC & _).
  pose proof (genv_RHEAP _ _ _ _ _ _ _ E) as (st & LB0 & HP & _ & MR & [_ AR]).
  pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN0 : In b LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP | exact HbL]).
  destruct (rblock_inside st LB0 m b MF MR IN0) as (r & g & idx & Hr & Hk & _ & LOB & HIB & BZ & B4K & BCE & BIMG).
  pose proof MR as (WF & _ & _ & _ & _ & SH). destruct (SH _ _ Hr Hk) as [WR _].
  pose proof WF as (_ & WR' & _). destruct (WR' _ _ Hr) as (_ & RAL & _).
  lazymatch type of HIB with _ <= ?B + ?RR =>
    assert (RM : RR mod 4096 = 0);
    [ unfold OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.round_up_pg,
             OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec.Malloc.PGSZ;
      change (4096 - 1) with (Z.ones 12); rewrite Z.land_ones by lia; change (2 ^ 12) with 4096;
      Z.div_mod_to_equations; lia
    | exists B, RR ]
  end.
  split; [exact WR|]. split; [exact LOB|]. split; [exact HIB|]. split; [exact BZ|]. split; [exact RAL|].
  split; [exact RM|]. split; [lia|]. split; [exact B4K | exact BIMG].
Qed.

(** The bytes after an owned block, up to the next 8-aligned address, are readable and below [lo]: they lie in
    the block's region. *)
Lemma g_owned_slack_lo : forall c s m O sp tp lo, genv c s m O sp tp lo ->
  Forall (fun iv => exists sl : list byte, bytes_at usegs m (snd iv) sl /\ (- snd iv) mod 8 <= Z.of_nat (length sl)
                    /\ snd iv + Z.of_nat (length sl) <= lo) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo E. apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (g_owned_region _ _ _ _ _ _ _ b E Hb) as (base & R & WR & LOB & HIB & BZ & BA & RA & BLO & B4K & BIMG).
  set (e := blk_addr b + blk_size b) in *.
  assert (K : 0 <= (- e) mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  assert (KE : e + (- e) mod 8 <= base + R) by (Z.div_mod_to_equations; lia).
  destruct (rwr_at_bytes_exist m e ((- e) mod 8)) as (bs & Lbs & Bbs).
  - destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|].
    intros i Hi. replace (e + i) with (base + (e - base + i)) by lia. apply W2. lia.
  - lia.
  - lia.
  - exists bs. rewrite Lbs. split; [exact Bbs | split; lia].
Qed.

(** [law_owned_slack] (gz_error's strlen of the path). *)
Lemma g_owned_slack : law_owned_slack usegs gaddr genv.
Proof.
  intros c s m O sp tp lo E. eapply Forall_impl; [| exact (g_owned_slack_lo c s m O sp tp lo E)].
  intros iv (sl & B & K & _). exists sl. split; assumption.
Qed.

(** An owned block is writable memory (snprintf writes into gz_open's path block and gz_error's message block). *)
Lemma g_owned_cells : forall c s m O sp tp lo (p : gptr) n, genv c s m O sp tp lo -> In (p, n) O ->
  exists jd, rw_cells usegs m (gaddr p) [CB (Z.to_nat n) jd].
Proof.
  intros c s m O sp tp lo [bp A] n E Hin.
  assert (Hb : In (oblock ((bp, A), n)) (oblocks O)) by (apply in_map; exact Hin).
  destruct (g_owned_region _ _ _ _ _ _ _ _ E Hb) as (base & R & WR & LOB & HIB & BZ & BA & RA & BLO & B4K & BIMG).
  cbn [oblock blk_addr blk_size fst snd] in LOB, HIB, BZ. cbn [gaddr snd].
  assert (WA : wr_at usegs m A n).
  { destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|].
    intros i Hi. replace (A + i) with (base + (A - base + i)) by lia. apply W2. lia. }
  destruct (rwr_at_bytes_exist m A n WA ltac:(lia) ltac:(lia)) as (bs & Lbs & Bbs).
  exists bs. rewrite <- Lbs. apply rw_cells_of_u8arr. split; [exact Bbs|]. rewrite Lbs, Z2Nat.id by lia. exact WA.
Qed.

End WithCeiling.
