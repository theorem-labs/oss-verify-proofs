(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem Mem Cells Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsAsan. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.X2W.AS Require Import MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.X2W Require Import AsanMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg ABytes StdioFiles Stdio_kit Stdio_iface F_syscalls AExit F_module_dtor AHarness_iface ADriver_iface.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Uint63.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require HexScanFast RwZeroFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_handoff0 () := KReplay.lz_vm "##xzI47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u><6option!uA/5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport5mfact00C!t:~!t:'8!t:$_ok!t;y5AsanW4AImg5asegs!uJ|=MainFactsAsan>!sZ$mem_factsK!xg15Logic2ex01I!s@;0!yC<4list!sF4!s`%3and00C9!u[r3Lib4Step8rw_cells!|A>Z!{tI1!x`~W:StdioFiles:file!u'%!vq=bool!vVv4Spec5!tZ$9so_active!t4~o;stdout_initC56Stdlib6ZArith6BinInt1Z3add!x-@1!tqy6Prelim7zlength!u~~o6so_buf!t1~o8so_first!yL~!yL$lbf_nl!#3/9q00!xV<4landC!#;E?;bv_unsignedK!#3w@2I!#3\v5Cells4cell00K!t0~!t0$5!uZ<3nat!#4f-!sE71!v@B1C!#=T:!y>$nC!#>=;!{w~!{w&8to_bytes!yD<2leK!#5v@2!ybA7Z_to_bv!u|<repeatK!#:V;!#8`t3X2!#8_%;AD_handoff0:aimg_chunk!#=/9q!xZ?!v&$1C4!vf&!u[%4List7existsb!xW<4andb!#7><le!sC=6of_natC!|1}:cells_size!#3s74True!#GS-!sB41!tl~8!tl%wf!t2x7InitMem:rw!|5%_b!uB~;!uB%!t7$I!y^'9micromega:ZM!s1';!xt%!tM$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#BH<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!v#E3!sIE7!#4L<pow!#=7~cell01!t0~!t0%4!#6`<modulo!sF<>pow_pos_nonneg!#<7=!#HI<:pow!sf'!#Lm}=F_!uC$e_dtor5gdesc!xG=sub!t[~W=ADriver_iface6ASTAGE!t?~!t?2:!t?%_LEN!uy34Znat5Nat2Z3inj!y0=to_natC!#;@68eq_ind_r!t'9Z2Nat2id!uf~!uf2<!uf,_Z!#@46=!#Bf$_!#EK%!uK+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#Cc~m?!#]S&_image0!~-86!~-%!#<Z5;Zify!u'&7rew_iff!#6S<max!sjB9and!|Z%!sOB!ta$ff!sLB5mkrel!#4R8iff!z9$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!#4&,!t~<app!so?@!#La$_!#6|$_eq!uS87iff_sym!#8'=7inj!wt7!sI-9i!#=nC8max_spec!#Z%8or!#M23!#lO42!#jr~!#jr&:mimg_cover!#JP?2!#J2E8!sJF5!#E,D2!#HQH5!~^x6MStateC!#WF%_!#^2,C;!#Vp~!#Vp'7CANSEC48rwz_fa!#aju2AS;HexScanFast5scanP!t4~!t4$:byte_zeroIC6!t9,!t2?6images<AsanOriginalJ!s3/_seg!#T1%003C6!#95'!#hu%6Cyclic5Int63<Uint63Axioms4of_Z".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition ho_pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | _, _ => false
  end.
Lemma ho_pfact_eqb_eq : forall f g, ho_pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat (apply andb_prop in H as [H ?X]);
    repeat match goal with
    | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
    | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K
    | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
    end; subst; reflexivity.
Qed.
Lemma ho_pfact_find : forall V (l : list pfact) f,
  Forall (pfact_ok V) l -> existsb (ho_pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply ho_pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

End CANSEC1.
Ltac mf V m HM f H := pose proof (mfact_find asegs V m _ f HM ltac:(vm_compute; reflexivity)) as H; cbn [mfact_ok zv cellw] in H.
Ltac pf V HP f H := pose proof (ho_pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv] in H.

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Lemma aimg_chunk : forall V m (l : list mfact) A cs,
  Forall (mfact_ok asegs V m) l ->
  existsb (fun f => match f with MImg lo' hi' => (lo' <=? A) && (A + Z.of_nat (cells_size cs) <=? hi') | _ => false end) l = true ->
  cells_wf cs -> rw_bytes_b asegs A (cells_bytes cs) = true -> 0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  rw_cells asegs m A cs.
Proof.
  intros V m l A cs HM HE WF HB HA HHI.
  pose proof (cells_bytes_length cs WF) as LEN.
  assert (R : forall i, A <= i < A + Z.of_nat (cells_size cs) -> m (wa i) = None).
  { eapply mimg_cover; [exact HM| exact HE]. }
  eapply rw_cells_recast; [apply (rw_cells_image0 asegs m A (cells_bytes cs))| exact WF| cbn [cells_bytes cbytes]; rewrite app_nil_r; reflexivity| cbn; rewrite LEN, Nat.add_0_r; reflexivity].
  - intros a Ha. rewrite <- (Z_to_bv_bv_unsigned a). apply R. rewrite LEN in Ha. lia.
  - exact HB.
  - exact HA.
  - rewrite LEN. exact HHI.
Qed.

(* [comment removed for export] *)
End CANSEC2.
Ltac aimg V m HM A cs H :=
  pose proof (aimg_chunk V m _ A cs HM ltac:(vm_compute; reflexivity) ltac:(cbn; repeat split; exact I)
                ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(cbn; lia)) as H.

Notation z64 := (Z_to_bv 64 0).

(* [comment removed for export] *)
Section CANSEC3. Context {rc : runConstT}.
Lemma stderr_wfile0_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> stderr_wfile0 m.
Proof.
  intros V m HM. exists (Z_to_bv 64 5), z64, 0, 0, (repeat (Z_to_bv 8 0) 80).
  split; [| split; [vm_compute; reflexivity| split; [left; reflexivity| lia]]].
  aimg V m HM 0xd4440 (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x67bec0 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) H. exact H.
Qed.

Lemma stdout_file_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> stdout_file m stdout_init.
Proof.
  ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#$@Wp%1p%2p'2g0000S10g000OS11pB100!s4$mS12g001PS13g001nS14Q!s%1g002SS15O1O1S16O1S17O1!s4%8O1S19O1S1:g0038Q12Q13Q17O1S1;O1S1<O!t<,3Zg004;S1=g005gg007TS1>f1f0O3g009;S1?!s0$;1S1@Q1:Q!s~$;KS1A!s4%Q1Ag00;eS1BQ1<O1S1CQ1CQ1A!s+$Cg00<ES1Dg00<`S1EQ1>f5g00>CS1F!uK2>aS1GQ1G!s:'G!s+-!s85GQ!ux'H!us%!s$AS1Ig00?FS1Jf3g00A8S1KQ11g00AXS1Lg00C>S1MO1g00DfS1NQ!to0!td/G!s/-G!s8:4Q1HO1S1O!tiE!s$%S1P!t@14Q18!sE/QO2S1Rg00ECS1Sn010!s#$20100S1TQ!uE$Q1LQ1MO1Q1NQ1Pg00EaS1U!u^%GFS1V!sD$O2S1WO2Q!sm0!zP$X!sm3P!sK6YQ!vY'Hi!sM&F!v=4!x%2!x>5!v8$S1ZO!v5B[!wO7!t%5!tG+!swB!uC3\!uZ$Q!t3$5O1f2!uS+JN!uS0!t+%!z2&]!s,%^!sC$G!s%~!t?'_!uJ?!s$C!uj01S1`f1O;O4Q!}N$L4S1a!uh%LNS1bg00LlS1cQ19f3O2!wD46!s~,S1d!y\$O3Q1DQ!~<&!z6%MVS1eg00N6S1fg00OXS1gg00Q:S1hQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00QYS1iO1!s$~!s$fS1j!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1kf0O2g00R8S1lQ1fO1O3S1mO4Q1DQ1a!#mX$RXS1nQ1<g00S7S1oQ11Q!#i@,p!#nl%SWS1q!s?+1S1rO3!#ci$U<S1sQ1WQ1QO2!s}$K!#iX&g00UXS1tO3!s>$BQ11O!t++Q1l!s6$O3!#pA$O2S1uO2S1vO2O2O2i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3g00V8S1wQ19Q1FQ1]!uJ%xQ!#p}&!#pY'!s/-!#eB&4Q1IQ1JQ1xQ1TQ1XQ1YQ!#iG6!#fn+!u[$1Q1bQ1c!tA$xO2Q!#fD'S1y!t'0PQ!wQ%!ue&!uY'!uQ'!uI%Q!u3&SO2S1z!u-$!t}:3!t}FQ1z!t~1y!sf0!t`@g00V^S1{Q1<!tc$;!tc&|Q1jO3S1}!tk-!sz'2!tbLQ1}O;S1~!tf52!tf:Q!tY&|Q1kO3S20g00W=S21!s^&1!tJ-S!s%'[!tJ6^!tJ%22O4S23!tM3!#q\$eQ1fQ1gQ1kQ20O2Q!|],24O4S25!|`+Q!|[$Q1iQ20O3Q1q!{M+1S26O3S27!sR$sQ1U!yC$!sD&2!|M$S28!|P'tQ1tO3S29!|I0l!s-0!|I'S2:O2S2;O2S2<O2S2=!~V$WXS2>f2f1Q1?Q1IQ22f0g00YJS2?Q1Kg00YdS2@O2S2A!tE%g00ZDS2BQ1=!s%'Kf0!t[%!s%+g00Z`S2Cg00[>S2D!w1$O2Q2DQ1NQ1Ig00[[S2Eg00\;S2FQ22O!uY$S2Gf0O2O2!sq+i241fi251ai261wi271vi281ni291ci2:3lo'i2;3hi'n011240009301251261272!s1%8!s9=81292112:12;!sA'!s-3!yh$4Q1?O3Q2@O3dQ!{V$]aS2HQ1DQ!s+~!s+L1aQ10Q1j!|}%2IQ2HO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2!yn$RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_!yi$^=S2`Q21Q2HQ2_Q!s2,^!s2-]!s2-\!s2-[!s2-Z!s2-Y!s2-X!s2-W!s2-V!s2-U!s2-T!s2-S!s2-R!s2-Q!s2-P!s2-O!s2-N!s2-M!s2-L!s2-K!s2-J!s2'I!s5$?!wc%O2Q2`O4!s$Qg00^YS2a!|6$eQ!}B-`=S2bQ1>!|c%aeS2c!|[%!ze'1lg00cLS2dO1Q1BQ2dO1g00d8S2eQ11!s3%VS2f!s3'e4S2gg00eXS2h!s;'fCS2ig00fbS2jQ2jg00gBS2kg00gbS2l!#z^$hMS2mQ11!#8F$2ng00i0S2oQ!s<&IO2S2p!uE$iWS2qO7g00j7Q!t6&Q2kO2S2rg00jYf0f2!u_/kKf0f2O2!uM%g00l7!t8%f1O3O4S2si2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>Q1sQ1S!tc$f0i2?7__arith!sD$?Q1lQ!vQ/Q!vL&Q!vG&Q2g!u,,iQ!v3$Q2kQ!v%'lVS2tQ11Q2p!ut'!$%|4!$#;/S2uO2O3Q2og00m9!sb$!s_/!$#o$2vO2Q19O3S2wO4Q2qO7Q2rQ2s!ul%!u`%!uW-NQ1IQ2u!}P$m\Q2v!su$8!#6j$xO2f0!uf'sQ2GQ2xO2eO;Q23f0i2@1H!sD$@Q21Q1yQ2=!{,$!xN%Q1yd!{E$5Q2<Q!#9<,PQ24f0!x&+Q!#8zAQ2CQ!#8p$P!#8p+PQ2EQ2FQ24!#8f&y!#8f1!#8:~!#8:5!#6[&kQ1kO3!~/-k!~/&Q2a!t|$!}T,Q!}O&PQ2c!u?%!}J,!yr]Q2nQ!|`,PO2S2z!xwGS!sS$!x],!tQ`!{@%z!tT'QO2S2{!zz$Q!zUIRQ!z;4y!z;,5!s?&!z6$27Q2;!w4$CQ26O2!s:$8Q2:!veh{!vZJQ!t|2EQ!#Lv%!#B{&O!u~%eQ28eQ29!u#$!#Bq0O2i2A2_H!yu$A!#8'+Q!#Dx-IQ!#F`0!#Df5p!#Df%rO3Q1u!#Fo$O2e!su'i2B2HM!t3$Bi2C1m!s1$Ci2D1V!s1$Do").
Qed.

(* [comment removed for export] *)
Lemma canary_seg_bytes : forall k, (k < 8)%nat ->      (* [comment removed for export] *)
  segment_byte_at (seg_bytes TgtO_zlib_uncompress_fuzzer_asan_segment_003) (0x67b7f8 - 0xd1000 + N.of_nat k)%N = Some (Z_to_bv 8 0).
Proof. intros k Hk. do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma canary_wr_at : forall m, wr_at asegs m 0x67b7f8 8.
Proof.
  intros m. split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
  destruct (m (wa (0x67b7f8 + i))) as [b|] eqn:E; [discriminate|].
  rewrite wa_unsigned by lia. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 (0x67b7f8 + i)); destruct (Z.leb_spec0 (0x67b7f8 + i + 1) 0x3b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x3b000 (0x67b7f8 + i)); destruct (Z.leb_spec0 (0x67b7f8 + i + 1) 0xcc000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xcc000 (0x67b7f8 + i)); destruct (Z.leb_spec0 (0x67b7f8 + i + 1) 0xd1000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xd1000 (0x67b7f8 + i)); destruct (Z.leb_spec0 (0x67b7f8 + i + 1) 0x67e000); cbn [andb]; try lia.
  replace (seg_writable TgtO_zlib_uncompress_fuzzer_asan_segment_003) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base TgtO_zlib_uncompress_fuzzer_asan_segment_003)) with 0xd1000 by (vm_compute; reflexivity).
  replace (Z.to_N (0x67b7f8 + i - 0xd1000)) with (0x67b7f8 - 0xd1000 + N.of_nat (Z.to_nat i))%N by lia.
  rewrite canary_seg_bytes by lia. discriminate.
Qed.
Lemma ssp_guard_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> rw_cells asegs m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
Proof.
  intros V m HM. mf V m HM (MRo (ZLit 6797304) 8 (ZV 45)) H. unfold ssp_guard.
  pose proof (cellw_bytes 8 (V 45%nat) eq_refl) as (Cb & Cs & Cwf). change (cellw 8 (V 45%nat)) with (C8 (Z_to_bv 64 (V 45%nat))) in Cb, Cs, Cwf.
  split.
  - split; [cbn; split; [exact Cwf| exact I]|]. cbn [cells_bytes]. rewrite app_nil_r, Cb. exact H.
  - cbn [cells_size]. rewrite Cs. apply canary_wr_at.
Qed.

Lemma errno_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> rw_cells asegs m 0x65b714 [C4 z64].
Proof. intros V m HM. aimg V m HM 0x65b714 [C4 z64] H. exact H. Qed.
(* [comment removed for export] *)
Lemma run_rw_cells : forall m A n (b : byte),
  0 <= n -> (forall i, 0 <= i < n -> m (wa (A + i)) = Some b) -> wr_at asegs m A n ->
  rw_cells asegs m A [CB (Z.to_nat n) (repeat b (Z.to_nat n))].
Proof.
  intros m A n b Hn Hz (W1 & W2 & W3). split.
  - split; [cbn; split; [rewrite repeat_length; reflexivity| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite repeat_length, Z2Nat.id by lia; lia|].
    intros i Hi. rewrite repeat_length in Hi. rewrite (nth_error_repeat b Hi).
    unfold mrd. rewrite (Hz (Z.of_nat i) ltac:(lia)). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|]. exact W3.
Qed.

Lemma rw_cells_join : forall m A n1 n2 (j1 j2 : list byte),
  rw_cells asegs m A [CB n1 j1] -> rw_cells asegs m (A + Z.of_nat n1) [CB n2 j2] ->
  rw_cells asegs m A [CB (n1 + n2)%nat (j1 ++ j2)].
Proof.
  intros m A n1 n2 j1 j2 H1 H2.
  pose proof H1 as [[[L1 _] _] _]. pose proof H2 as [[[L2 _] _] _]. cbn in L1, L2.
  assert (H : rw_cells asegs m A ([CB n1 j1] ++ [CB n2 j2])).
  { apply (proj2 (rw_cells_app asegs m A [CB n1 j1] [CB n2 j2])). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_recast; [exact H| cbn; split; [rewrite app_length; lia| exact I]| cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity| cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma rw_C1_CB : forall m A (b : byte), rw_cells asegs m A [C1 b] -> rw_cells asegs m A [CB 1 [b]].
Proof. intros m A b H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| reflexivity| reflexivity]. Qed.

Lemma bytes_eq_of_unsigned : forall (bs bs' : list byte), map bv_unsigned bs = map bv_unsigned bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH]; intros [|b' bs'] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hb Hbs. f_equal; [apply bv_eq; exact Hb| apply IH; exact Hbs].
Qed.

(* [comment removed for export] *)
Lemma rw_C8_C4 : forall m A (v lo hi : word),
  rw_cells asegs m A [C8 v] -> cells_bytes [C4 lo; C4 hi] = cells_bytes [C8 v] -> rw_cells asegs m A [C4 lo].
Proof.
  intros m A v lo hi H E.
  assert (H' : rw_cells asegs m A ([C4 lo] ++ [C4 hi])).
  { eapply rw_cells_recast; [exact H| cbn; tauto| exact E| reflexivity]. }
  apply (proj1 (rw_cells_app asegs m A _ _)) in H'. exact (proj1 H').
Qed.

Lemma wr_at_sub' : forall m a n a' n', wr_at asegs m a n -> 0 <= a' -> a <= a' -> a' + n' <= a + n -> wr_at asegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

End CANSEC3.
Ltac norm_addr := match goal with |- rw_cells _ _ ?A _ => let a := eval vm_compute in A in change A with a end.

(* [comment removed for export] *)
Section CANSEC4. Context {rc : runConstT}.
Lemma zchunk_pointwise : forall m A n, rw_cells asegs m A [CB (Z.to_nat n) (zeros n)] -> 0x67e000 <= A ->
  forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0).
Proof.
  intros m A n [[_ B] _] HA i Hi. cbn [cells_bytes cbytes app] in B. rewrite app_nil_r in B. destruct B as (B0 & B1 & B).
  unfold zeros in B1, B. rewrite repeat_length in B1, B.
  specialize (B (Z.to_nat i) ltac:(lia)).
  rewrite (nth_error_repeat (Z_to_bv 8 0)) in B by lia. rewrite Z2Nat.id in B by lia.
  rewrite ref_mrd_overlay in B; [exact B|]. right. rewrite wa_unsigned; lia.
Qed.

(* [comment removed for export] *)
Definition zlit_of (e : zexp) : option Z := match e with ZLit z => Some z | _ => None end.
Lemma zlit_of_zv : forall V e z, zlit_of e = Some z -> zv V e = z.
Proof. intros V e z H. destruct e; cbn in H; try discriminate. injection H as ->. reflexivity. Qed.
Definition mzero_covb (lo n : Z) (f : mfact) : bool :=
  match f with
  | MZero a n' => match zlit_of a with Some a' => (a' <=? lo) && (lo + n <=? a' + n') | None => false end
  | MZeroC a n' => match zlit_of a with Some a' => (0x67e000 <=? a') && ((a' <=? lo) && (lo + n <=? a' + n')) | None => false end
  | _ => false
  end.
Lemma mzero_cover : forall V m (l : list mfact) lo n,
  Forall (mfact_ok asegs V m) l -> existsb (mzero_covb lo n) l = true ->
  forall i, 0 <= i < n -> m (wa (lo + i)) = Some (Z_to_bv 8 0).
Proof.
  intros V m l lo n HM HE i Hi. apply existsb_exists in HE as (f & Hin & Hf).
  pose proof (proj1 (Forall_forall _ _) HM f Hin) as K.
  destruct f as [? ? ?|a k|? ? ?|a k|? ? ?|? ?|? ?|? ?|? ?]; try discriminate; cbn [mzero_covb] in Hf;
    destruct (zlit_of a) as [a'|] eqn:E; try discriminate; apply (zlit_of_zv V) in E; cbn [mfact_ok] in K; rewrite E in K.
  - apply andb_prop in Hf as [H0 Hf]. apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H0. apply Z.leb_le in H1. apply Z.leb_le in H2.
    replace (lo + i) with (a' + (lo + i - a')) by lia. apply (zchunk_pointwise m a' k K); lia.
  - apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
    replace (lo + i) with (a' + (lo + i - a')) by lia. apply K. lia.
Qed.

Section HandoffFacts.
  Variables (V : nat -> Z) (m : word -> option byte).
  Hypothesis HM : Forall (mfact_ok asegs V m) asan_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.

  (* [comment removed for export] *)
  Let WSH : wr_at asegs m 0x7fffa000 0xcdc00.
  Proof. mf V m HM (MWr (ZLit 2147459072) 842752) H. exact H. Qed.
  (* [comment removed for export] *)
  Lemma sh_zero1 : forall i, 0 <= i < 9452 -> m (wa (2147459072 + i)) = Some (Z_to_bv 8 0).
  Proof. mf V m HM (MZero (ZLit 2147459072) 9452) H. exact H. Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rwz_fast : forall A n, 0xd1000 <= A -> 0 <= n -> A + n <= 0x67e000 ->
    HexScanFast.scanP (HexScanFast.byte_zeroI TgtO_zlib_uncompress_fuzzer_asan_seg_bytes_003) 64 (Uint63.of_Z (A - 0xd1000)) (Uint63.of_Z n) = true ->
    rw_bytes_b asegs A (repeat (Z_to_bv 8 0) (Z.to_nat n)) = true.
  Proof.
    apply (RwZeroFast.rw_bytes_b_zero_fast asegs TgtO_zlib_uncompress_fuzzer_asan_segment_003 TgtO_zlib_uncompress_fuzzer_asan_seg_bytes_003 0xd1000 0x67e000);
      [ reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity
      | intros z H1 H2; rewrite a_find_segment_1 by lia;
        repeat match goal with |- context [(?a <=? z) && (z + 1 <=? ?b)] =>
          first [ replace ((a <=? z) && (z + 1 <=? b)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia)
                | replace ((a <=? z) && (z + 1 <=? b)) with false by (symmetry; apply andb_false_iff; first [left; apply Z.leb_gt; lia | right; apply Z.leb_gt; lia]) ] end;
        reflexivity
      | lia ].
  Qed.
  Lemma img_zero_chunk : forall A n,
    existsb (fun f => match f with MImg lo' hi' => (lo' <=? A) && (A + n <=? hi') | _ => false end) asan_mem_facts = true ->
    rw_bytes_b asegs A (repeat (Z_to_bv 8 0) (Z.to_nat n)) = true -> 0 <= A -> 0 <= n -> A + n <= 2^64 ->
    rw_cells asegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros A n HE HB HA Hn HHI.
    pose proof (rw_cells_image0 asegs m A (repeat (Z_to_bv 8 0) (Z.to_nat n))) as K. rewrite repeat_length in K. apply K.
    - intros a Ha. rewrite <- (Z_to_bv_bv_unsigned a). apply (mimg_cover asegs V m _ A (A + n) HM HE). rewrite Z2Nat.id in Ha by lia. lia.
    - exact HB.
    - exact HA.
    - rewrite Z2Nat.id by lia. exact HHI.
  Qed.
  Lemma sh_tab1 : forall i, 0 <= i < 256 -> m (wa (2147469580 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469580 256 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab2 : forall i, 0 <= i < 16 -> m (wa (2147469900 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469900 16 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab3 : forall i, 0 <= i < 4 -> m (wa (2147468552 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147468552 4 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab4 : shadow_bytes m 2147468556 2147468557 (fun _ => 6).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147468556) 1 (ZLit 6)) K1. apply (shadow_bytes_of_rw_cells_C1 asegs m 2147468556 6 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab5 : forall i, 0 <= i < 7 -> m (wa (2147469532 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469532 7 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab6 : shadow_bytes m 2147469539 2147469540 (fun _ => 6).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147469539) 1 (ZLit 6)) K1. apply (shadow_bytes_of_rw_cells_C1 asegs m 2147469539 6 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab7 : forall i, 0 <= i < 7 -> m (wa (2147469544 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469544 7 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab8 : shadow_bytes m 2147469551 2147469552 (fun _ => 6).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147469551) 1 (ZLit 6)) K1. apply (shadow_bytes_of_rw_cells_C1 asegs m 2147469551 6 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab9 : forall i, 0 <= i < 8 -> m (wa (2147469556 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469556 8 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab10 : forall i, 0 <= i < 8 -> m (wa (2147469568 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469568 8 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab11 : shadow_bytes m 2147468524 2147468525 (fun _ => 4).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147468524) 1 (ZLit 4)) K1. apply (shadow_bytes_of_rw_cells_C1 asegs m 2147468524 4 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab12 : forall i, 0 <= i < 32768 -> m (wa (2148242832 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2148242832 32768 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero4 : forall i, 0 <= i < 2148242832 - 2148234632 -> m (wa (2148234632 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148234632 (2148242832 - 2148234632) HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero5 : forall i, 0 <= i < 2148300896 - 2148300760 -> m (wa (2148300760 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148300760 (2148300896 - 2148300760) HM ltac:(vm_compute; reflexivity)). Qed.

  (* [comment removed for export] *)
  Lemma zrun_chunk : forall base len A n,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= A -> 0 <= n -> A + n <= base + len -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xcdc00 ->
    rw_cells asegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros base len A n Hz H1 H2 H3 H4 H5. apply run_rw_cells; [lia| | eapply wr_at_sub'; [exact WSH| lia| lia| lia]].
    intros i Hi. replace (A + i) with (base + (A - base + i)) by lia. apply Hz. lia.
  Qed.
  Lemma fill_chunk : forall A n c,
    (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 c)) -> 0 <= n -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xcdc00 ->
    rw_cells asegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 c) (Z.to_nat n))].
  Proof. intros A n c Hf H2 H4 H5. apply run_rw_cells; [lia| exact Hf| eapply wr_at_sub'; [exact WSH| lia| lia| lia]]. Qed.

  (* [comment removed for export] *)
  Lemma astat_shg0 : exists j, rw_cells asegs m 0x7fffc4ec [CB 4 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468524) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468525) 3 249) F1.
    eexists. change 4%nat with (1 + 3)%nat.
    eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 3 249 F1); lia.
  Qed.
  Lemma astat_shg1 : exists j, rw_cells asegs m 0x7fffc508 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468556) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468557) 7 249) F1.
    eexists. change 12%nat with (4 + (1 + 7))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468552 4 2147468552 4 (mzero_cover V m _ 2147468552 4 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg2 : exists j, rw_cells asegs m 0x7fffc514 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468566) 1 (ZLit 7)) K1.
    mf V m HM (MFill (ZLit 2147468567) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468564 2 2147468564 2 (mzero_cover V m _ 2147468564 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg3 : exists j, rw_cells asegs m 0x7fffc51c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468575) 1 (ZLit 3)) K1.
    mf V m HM (MFill (ZLit 2147468576) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468572 3 2147468572 3 (mzero_cover V m _ 2147468572 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg4 : exists j, rw_cells asegs m 0x7fffc524 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468582) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468583) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468580 2 2147468580 2 (mzero_cover V m _ 2147468580 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg5 : exists j, rw_cells asegs m 0x7fffc52c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468591) 1 (ZLit 1)) K1.
    mf V m HM (MFill (ZLit 2147468592) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468588 3 2147468588 3 (mzero_cover V m _ 2147468588 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg6 : exists j, rw_cells asegs m 0x7fffc534 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468598) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468599) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468596 2 2147468596 2 (mzero_cover V m _ 2147468596 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg7 : exists j, rw_cells asegs m 0x7fffc53c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468606) 1 (ZLit 3)) K1.
    mf V m HM (MFill (ZLit 2147468607) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468604 2 2147468604 2 (mzero_cover V m _ 2147468604 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg8 : exists j, rw_cells asegs m 0x7fffc544 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468615) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147468616) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468612 3 2147468612 3 (mzero_cover V m _ 2147468612 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg9 : exists j, rw_cells asegs m 0x7fffc54c [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468624) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468625) 7 249) F1.
    eexists. change 12%nat with (4 + (1 + 7))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468620 4 2147468620 4 (mzero_cover V m _ 2147468620 4 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg10 : exists j, rw_cells asegs m 0x7fffc558 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468635) 1 (ZLit 1)) K1.
    mf V m HM (MFill (ZLit 2147468636) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468632 3 2147468632 3 (mzero_cover V m _ 2147468632 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg11 : exists j, rw_cells asegs m 0x7fffc560 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468643) 1 (ZLit 2)) K1.
    mf V m HM (MFill (ZLit 2147468644) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468640 3 2147468640 3 (mzero_cover V m _ 2147468640 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg12 : exists j, rw_cells asegs m 0x7fffc568 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468652) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147468653) 7 249) F1.
    eexists. change 12%nat with (4 + (1 + 7))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468648 4 2147468648 4 (mzero_cover V m _ 2147468648 4 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg13 : exists j, rw_cells asegs m 0x7fffc574 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468663) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468664) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468660 3 2147468660 3 (mzero_cover V m _ 2147468660 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg14 : exists j, rw_cells asegs m 0x7fffc57c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468670) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468671) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468668 2 2147468668 2 (mzero_cover V m _ 2147468668 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg15 : exists j, rw_cells asegs m 0x7fffc584 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468679) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468680) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468676 3 2147468676 3 (mzero_cover V m _ 2147468676 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg16 : exists j, rw_cells asegs m 0x7fffc58c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468686) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468687) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468684 2 2147468684 2 (mzero_cover V m _ 2147468684 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg17 : exists j, rw_cells asegs m 0x7fffc594 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468695) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468696) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468692 3 2147468692 3 (mzero_cover V m _ 2147468692 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg18 : exists j, rw_cells asegs m 0x7fffc59c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468702) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147468703) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468700 2 2147468700 2 (mzero_cover V m _ 2147468700 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg19 : exists j, rw_cells asegs m 0x7fffc5a4 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468710) 1 (ZLit 7)) K1.
    mf V m HM (MFill (ZLit 2147468711) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468708 2 2147468708 2 (mzero_cover V m _ 2147468708 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg20 : exists j, rw_cells asegs m 0x7fffc90c [CB 320 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469836) 64 249) F1.
    eexists. change 320%nat with (256 + 64)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469580 256 2147469580 256 (mzero_cover V m _ 2147469580 256 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 64 249 F1); lia.
  Qed.
  Lemma astat_shg21 : exists j, rw_cells asegs m 0x7fffca4c [CB 20 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469916) 4 249) F1.
    eexists. change 20%nat with (16 + 4)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469900 16 2147469900 16 (mzero_cover V m _ 2147469900 16 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg22 : exists j, rw_cells asegs m 0x7fffc5b4 [CB 160 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147468852) 32 249) F1.
    eexists. change 160%nat with (128 + 32)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468724 128 2147468724 128 (mzero_cover V m _ 2147468724 128 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 32 249 F1); lia.
  Qed.
  Lemma astat_shg23 : exists j, rw_cells asegs m 0x7fffc654 [CB 640 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469396) 128 249) F1.
    eexists. change 640%nat with (512 + 128)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468884 512 2147468884 512 (mzero_cover V m _ 2147468884 512 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 128 249 F1); lia.
  Qed.
  Lemma astat_shg24 : exists j, rw_cells asegs m 0x7fffc8dc [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469539) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469540) 4 249) F1.
    eexists. change 12%nat with (7 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469532 7 2147469532 7 (mzero_cover V m _ 2147469532 7 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg25 : exists j, rw_cells asegs m 0x7fffc8e8 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469551) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469552) 4 249) F1.
    eexists. change 12%nat with (7 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469544 7 2147469544 7 (mzero_cover V m _ 2147469544 7 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg26 : exists j, rw_cells asegs m 0x7fffc8f4 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469564) 4 249) F1.
    eexists. change 12%nat with (8 + 4)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469556 8 2147469556 8 (mzero_cover V m _ 2147469556 8 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg27 : exists j, rw_cells asegs m 0x7fffc900 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469576) 4 249) F1.
    eexists. change 12%nat with (8 + 4)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469568 8 2147469568 8 (mzero_cover V m _ 2147469568 8 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg28 : exists j, rw_cells asegs m 0x7fffca68 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469931) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469932) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469928 3 2147469928 3 (mzero_cover V m _ 2147469928 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg29 : exists j, rw_cells asegs m 0x7fffca70 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469938) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469939) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469936 2 2147469936 2 (mzero_cover V m _ 2147469936 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg30 : exists j, rw_cells asegs m 0x7fffca78 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469947) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147469948) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469944 3 2147469944 3 (mzero_cover V m _ 2147469944 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg31 : exists j, rw_cells asegs m 0x800b9590 [CB (Z.to_nat 40960) j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2148275600) 8192 249) F1.
    eexists. replace (Z.to_nat 40960) with (Z.to_nat 32768 + Z.to_nat 8192)%nat by (rewrite <- Z2Nat.inj_add by lia; f_equal).
    eapply rw_cells_join; [apply (zrun_chunk 2148242832 32768 2148242832 32768 (mzero_cover V m _ 2148242832 32768 HM ltac:(vm_compute; reflexivity))); lia|]. rewrite Z2Nat.id by lia. norm_addr. apply (fill_chunk _ 8192 249 F1); lia.
  Qed.
  Lemma astat_shd : exists j, rw_cells asegs m 0x800128e8 [CB 256 j].      (* [comment removed for export] *)
  Proof. mf V m HM (MFill (ZLit 2147559656) 256 249) F1. eexists. apply (fill_chunk _ 256 249 F1); lia. Qed.

  Lemma gdesc_init :
       gdesc m 0xd4740 0x22760 0x4 0x20 0x1d202 0x22780 (2^64 - 1)
    /\ gdesc m 0xd4780 0x22840 0x26 0x60 0x19aaa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd47c0 0x228a0 0x17 0x40 0x1fcd3 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4800 0x228e0 0x1b 0x40 0x21dd6 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4840 0x22920 0x14 0x40 0x14bfa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4880 0x22960 0x19 0x40 0x13a96 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd48c0 0x229a0 0x14 0x40 0x1e2e8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4900 0x229e0 0x13 0x40 0x1937f 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4940 0x22a20 0x1d 0x40 0x1b426 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4980 0x22a60 0x24 0x60 0x114ed 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd49c0 0x22ac0 0x19 0x40 0x16df9 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4a00 0x22b00 0x1a 0x40 0x20fd8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4a40 0x22b40 0x25 0x60 0x114f4 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4a80 0x22ba0 0x1c 0x40 0x1ad36 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4ac0 0x22be0 0x16 0x40 0x20fe0 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4b00 0x22c20 0x1c 0x40 0x1f1f8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4b40 0x22c60 0x16 0x40 0x1d207 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4b80 0x22ca0 0x1e 0x40 0x1a532 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4bc0 0x22ce0 0x15 0x40 0x1c946 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4c00 0x22d20 0x17 0x40 0x11d18 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4c40 0x22da0 0x400 0x500 0x15ef5 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd4c80 0x232a0 0x1000 0x1400 0x19386 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd4cc0 0x246e0 0x3e 0x60 0x11d20 0x25300 (2^64 - 1)
    /\ gdesc m 0xd4d00 0x24740 0x3e 0x60 0x1dc16 0x25300 (2^64 - 1)
    /\ gdesc m 0xd4d40 0x247a0 0x40 0x60 0x176c3 0x25300 (2^64 - 1)
    /\ gdesc m 0xd4d80 0x24800 0x40 0x60 0x15eff 0x25300 (2^64 - 1)
    /\ gdesc m 0xd4dc0 0x24860 0x800 0xa00 0x15482 0x25300 (2^64 - 1)
    /\ gdesc m 0xd4e00 0x25260 0x80 0xa0 0x11d34 0x25300 (2^64 - 1)
    /\ gdesc m 0xd4e40 0x25340 0x1e 0x40 0x1d202 0x25400 (2^64 - 1)
    /\ gdesc m 0xd4e80 0x25380 0x16 0x40 0x1fcd3 0x25400 (2^64 - 1)
    /\ gdesc m 0xd4ec0 0x253c0 0x1c 0x40 0x21dd6 0x25400 (2^64 - 1)
    /\ gdesc m 0xd4f00 0x60ac80 0x40000 0x50000 0x1c93f 0x22703 (2^64 - 1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#,ipp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g00W=S10g00<ES11g00<`S12g007TS13p,1mg00>CS14g001nS15Q!s%1g00>aS16!s4$6!s%'!sF+6!s+/g002SS17O1O1S18O1S19O1S1:O1S1;!s<%<O1!s$%S1=!s1'!s$,S1>g00MVS1?g00N6S1@g00n9S1Ag00V8S1Bg001PS1CQ!ty4Q!tH'DO1S1EO1S1FO1S1GO1S1HO1S1IQ14!s[46Q!uT96Q!sj%JO1S1K!tp,LO1S1M!u05NO2O1Q1?Q1@Q1AQ1BQ!t>&!t]$O!sD;!tl$P!sD;5!w51!u-2!s//!u1%!ux&QO1S1RO1S1SO!w'6T!s1,UO2O1S1V!tK:!tE8L!sz7W!u96g00ECS1X!t2%Y!sD'Y!t;76!s%~!s%~!w0$ZO1S1[!u~%\!v;5!s$~!s$'2O1g00R8S1]Q1@O1O3O3O3S1^!s/%!s3%_O4S1`Q12Q!~Y+DfS1aQ1>!wI$!|<$bO2S1c!wh%g00o[S1d!wm$C!{v&eg011=S1fQ1P!y=-!|o$gO1S1hO1S1iO2!y#%!t^'S1jO4S1kO2Q11!s%$!tU'!z&@=O1S1l!uf3S1m!zoI6!s54KO1S1nO1S1oO1S1pO1S1q!vp5S1r!}JA6!~7&sO1S1t!sY%u!sY>!s%+8O1S1v!t4'wO1S1x!|/%y!~`@!s+>6Q1vO1S1z!u>5!uF,{!tkG!sv+!t,/n!sg%|O1S1}O1S1~!t+420!t+%^O3S21!z1+22O4S23!xZ/aQ1mQ!y|$24!t\'!yw%eQ1fQ1xQ!yR625O4S26O2S27!yUJ6Q!yM628!uwI!s+%qO1S29!sk5:!vh;6!v\-!#70$2;O1S2<O1S2=O1S2>!xX$2?!sd7HO1S2@!sG%A!t,=!ts2!s8+!#4#9S2B!sy%CQ!w_/DO4S2E!w_128!w_&F!w_62@!w_8GO4S2HO2S2I!~6M!w42!v=$JO1S2KO1S2LO1S2MO1S2N!uC5O!{$K!x#7P!x#>9O1S2QO1S2R!sL-!wO9!|486!s24F!tP3!t\1S!w^%T!w^0UO4S2V!w^2O!w^&WQ!w6%XO2S2Y!{oL!vf7Z!{oL!s/%pO1S2[O1S2!y~4S2]!#3a?!{j%^O1S2_O1S2`!un%a!w%F!vl/6!w+32_!tX3!tb/b!tb$!vy/cO4S2d!vy2Z!vy&e!vy&fO2S2g!#:AN!zi%h!tP5i!ziL!vq6j!vq;zO1S2k!va%l!zdR5!s516Q!#:W$!s$9S2m!va4nO4S2o!va2i!va&p!va&qO2S2r!z\M!vY6s!z\L6Q!zT%!u?4S2!#<|-!z+E!v=2!vX55Q1ZO1S2v!t83!tB/w!vQ4xO4S2y!vQ2s!vQ&z!vQ&{O2S2|!#6?O6Q!#6#$}O1S2!#=#430!z<LtO1S3!s\&2!si/3!zB;!sX$4!#5}C!}q=!vt,!#@A'S35!u;3O1S36!vo337O4S38!vo130!vo%39!vo%3:O2S3;!zBM!v_6<!#5xN!s2%oO1S3=O1S3>O1S3?!s{5@!vq;SO1S3A!#9pO!tN2!s5'2Q!tE3!tO/B!vn4CO4S3D!vn2<!vn&E!vn&FO2S3G!#5mO}O1S3H!tP5I!zWK!v^7J!#9`?1sO1S3KO1S3LO1S3M!sT/y!za:!vq-3!t<2N!vK4OO4S3P!vK2I!vK&QQ25O4S3RO2S3S!z;L!vC7T!vCF!vF+>!sf3O1S3U!yb/l!}^C!su-1!}d:2<O1S3V!t:5!tB,W!vN4XO4S3Y!vN2T!vN&Z!ys&[O2S3\!#DmR6Q2!xX$]O1S3^O1S3!#>N3S3`!vfI!sx'!}s%aO1S3b!ss5c!z;;:O1S3d!}sG!t7'1!#9_1!s%+G!tA1e!tR3f!w%4gO4S3h!w%2`!w%&i!w%&jO2S3k!zQM!vi6l!zQK!vY7m!vY;6Q!}f%nO1S3o!}fD!t2+!#:G'S3p!v14qO4S3r!v12l!v1&s!}\&tO2S3u!#5%N!y|%!#>>3S3w!#5%H!sk%!yt$x!sk5y!#51=RO1S3zO1S3{O2O1S3|!z#C!}u4!tR/!#ec$!s$7S3}!vl4~O4S40!vl2w!vl%41!yw%42O2S43!ywM!vd544!vdI6Q!v\645!v\:3VO1S46!vT$47!}UI!ts+!}4348!v;349O4S4:!v;144!v;&;!v;&<O2S4=!#CeQ3]O1S4>O1S4!#;O44@!z1L!s%%|O1S4AO1S4B!ss5C!v[-!yqE!t'+!#8z4!s%%[O1S4D!t53!t=,E!vd4FO4S4G!vd2@!vd&H!vd&IO2S4J!yyL!vT7K!yyK!vD7L!vD-!yaB!v2+!#k0+4M!ul4NO4S4O!ul2K!ul&P!ul&QO2S4R!#4UN!yJ%!#lg3S4T!#4UM!yB%U!sk5V!|w:2vO1S4W!|w%X!#4ME!w4-!tJ215Q1:!tH3!tR/Y!vi4ZO4S4[!vi2!#?N%4\!vi&]O2S4^!yWM!va6_!yWL!vY6`!#;K<2^O1S4aO1S4bO2!#I{P!vX2!s/$3!#g1,S4c!tZ5d!va4eO4S4f!va2_!va&g!va&hO2S4i!#C1R!ta$2JO1S4jO1S4kO1S4lO1S4m!th5n!zdL!#Ns44!#?$-!#e<'!#BlJ!t&/!s;%!u%$p!t//!#mA1S4r!vg4sO4S4t!vg2n!vg&u!vg&vO2S4w!zJM!vG6x!~,N1}!sf3O1S4!#?Y>5Q1h!sL%zO1S4!#mTJ5!#_}'S4|!s/'}O1S4~!{d=1!w=26!s534a!u3450!s3/1!tmJ!t:55Q3!#zn%S52!s,%3!t;5!#X;%^O3S55!xY+56O4S57!xY2x!xY%5!#n&'!#jd,4~!#jd659O4S5:O2S5;!#88OlO1S5<!t}5=!v%U!s;$!{R/!s|5>!w'@!y>$5?O1S5@O1S5A!sTA}O1S5BO1S5CO1S5D!sT>!}W2!s8$!#[t75!#?@$!wh/FO4S5!#?@15=!wh&H!wh65D!wh8IO4S5JO2S5K!}kL!w`7L!w`I6Q!zD7M!vC:4DO1S5NO2O1S5!#p0'y!t9H4qO1S5P!t71Q!~LL!u%/!s2%3nO1S5R!so%SO1S5TO1S5!#;V45V!|c-W!wy,XO4S5!#V215L!wy&Z!#N|$5[O2S5!#V2P6Q4kO1S5]O1S5^!t]5_!ugI!|@'5!w4$`!sn3O1S5a!v]-!wVE6!}<3!t:06Q!$1:6!t:,!#>m$!v^/cO4S5!#oN15!#=_%5e!v^&fO2S5g!{1M!vN6h!#3kM!vF9i!vF-!#=;+!#`7:6!v:7!s/-2!$8_5!t:,j!vF4kO4S5l!vF2h!vF&m!vF&nO2S5o!#7;N!yv%!#6G3S5q!|_O!sw-3!$6-,S5r!t#5s!veS!#3g$!#<//t!v=4uO4S5v!v=2q!v=&w!v=&xO2S5y!y]M!v56z!y]I6Q!uq7!#?}:!#9~$|!sD;BO1S5}!#9i@!tQ5!s/-!#?w4!td/~!vk360O4S61!vk2z!vk%62!tS'!#9}-}!#9}663O4S64O2S65!#HSR6Q4jO1S66O1S67O1S68!u0469!wSK!s2%5!#4I7S6!$/H;gO1S6;!#:e:|O1S6<!#9r@!#3X'!#:Q06=!w:4>O4S6?!w:169!w:&@!w:66<!w:8AO4S6BO2S6C!{OL!vz7D!~^I6Q!#;r56E!v4-!#Se5!$B^L!t6/R!t63!t>,F!t>%^O3S6G!vr,HO4S6I!vr2D!vr&J!#LJ$6KO2S6L!#62N!zN%!$G;46N!uNL6Q5TO1S6O!sk5!$1m-!#ZW42CQ!uX/QO4S6R!uX2N!uX&S!uX&TO2S6U!x|M!uP6!wxJ6Q!uH7!$GS-!#`?42T!uH0XO4S6!#B-16V!uH&!#q:%6[O2S6\!#B'N66!tf3!tj%]!wyN!s/,!#A8-6Q1w!t&7!t83^!#30@!s%-5@!sb3_!sbMC!sb3!#Zf=!s%35Q!#Ys56a!sgA!tQ2!yS6b!}T+!xU,cO4S6!#C}16]!xU&e!t<'!#5E-`!#5E7fO4S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2Q10Q1`Q1kg00WXS77p,1Vp!$KS$9;S78Q1>Q1_p,2HMg00YJg00A8S79g00YdS7:O2S7;g00L4S7<Q!s>$ZDS7=g004;S7>Q!s%&9f0g00UXS7?Q!s%-g00Z`S7@g00[>S7Af1Q1>O2Q7AQ1aQ1>g00[[S7Bg00\;S7CQ1!#X]$2S7Df0O2O2!sq+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120Q78O3Q7:O3dQ10g00]aS7EQ11Q!s+J7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2g00^=S7LQ10!sW$KQ!s2,J!s2-I!s2-H!s2-G!s2-F!s2-EQ7LQ7LO4S7MO4!s$/S7Ng00^YS7O!wN$eQ7;Q!xd'`=S7PQ13!w{%aeS7Q!ws%!u}+]g00cLS7RO1g00;eS7SQ!s3&d8S7Tg000OS7U!s8%VS7VQ!s3&e4S7Wg00eXS7X!s;'fCS7Yg00fbS7ZQ7Zg00gBS7[g00gbS7\Q7Ug00hMS7]Q7UQ1XO2S7^g00i0S7_Q!s<&>O2S7`O4g00iWS7aO7g00j7Q!t6&Q7[O2S7bg00jYf0f2!ui/kKf0f!zA$:O3dg00l7!t8%f1O3O4S7ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00U<S7dQ1X!th$f0i2;7__arith!sI$;g011]!#6X&!$LC$7eQ2@O2S7fg012ES7gQ1XQ7eO2Q!sq%2@O2Q!s<$g00m\Q!sW+hO2pB1000!s+%S7i!sX&7eO2S7jQ7Eg012a!sX%f1O3pB0000i2<2Ha!{P$<S7kQ!sP$!sa'!s{/!sF$lQ1]!xW$Q!x_&Q7T!v{&!xP%Q7W!w6,YQ!x<$Q7[Q!x2'lVS7mQ7UQ7`!w}&!u5%nO3Q7_g00m9!sD$!sA$!un$1IO3S7oO4Q7aO7Q7bQ7c!wJ%!w>%!w5%!u$$aQ1>!v@&hO2f0!w,%i2=6__sat!s6%=i2>!s6%1!s6$>Q7dQ7D!sY$eO;Q1`f0i2?1H!sD$?Q!#6F+Q78Q1cQ1jp,2HM!yT+Q7=Q!#5s/Q!#5n0Q7@Q!#5d$c!#5d+cQ7BQ7CQ1j!#5Z&p!#5Z1!#5-~!#5-37MQ7O!t[$!~g,Q!~b&cQ7Q!tv%!~],!xr]Q7^Q7_Q!xs21bO2S7qO3S7r!xXGX!vk$!xP'Q7fQ7iQ7kQ!z_b!te'r!te'4!}O%2S7s!z_$Q!zGLc!sc,!zL0!zB%!z8-p!z8,k!sK&?O4Q10Q27Q76!s/$3Q26!zG3mQ22!zG[m!zG,m!zG&22!zG't!zG~!zGENQ7O!t[$!zG5mQ7Q!tv%!zGo!xW%mO2S7u!z9Jm!z9~uQ!#5b%!z%Mm!#5J4!y|4t!y|+23!y|'!yh224Q25!yhZ24!yh+24!yh'5!#:q$vO2S7w!#54~!#54H25O1eS7x!yn324!yn$5O1S7y!#5:uuQ!#5/$z!ytI24!yt~zQ!#4wR24!#4wJw!yy,6!#4w1IQ75!s/$EQ2H!z538Q2D!z5[8!z5,8!z5'D!#4w&{!#4w~!#4wID!#4w528!z/$D!#4wv28O2S7|!z%J8!z%~|!#4wS28!#4wE{!y|,E!#4w:FQ2G!yh[F!yh,F!yh'G!#4w$}O2S7~!#4w~!#4wIGO1eS80!yn4F!yn$GO1S8!#C3v|!#4w$82!ytJF!yt}82!#4wTF!#4wJ~!yy,H!#4w1YQ7!s/%VQ2X!z53OQ2U!z5[O!z5,O!z5'!#ib$2S83!#4w~!#4wIU!#4w6O!z/$U!#4wwOO2S84!z%JO!z%~4!#4wTO!#4wD83!y|,V!#4w:W!#4w]W!yh,WQ7}O2S85!y^~!y^D!#4^5WQ!#4Vv84!#4V%6!ySJW!yS~6!#4VTW!#4VI85!yX,X!#4V1gQ73!s/$dQ2f!yl3ZQ2c!yl[Z!yl,Z!#4V&c!#4V&7!#4V~!#4VIc!#4V6ZQ7Q!tv%!#4VtZO2S88!z%JZ!z%~8!#4VTZ!#4VE7!y|,d!#4V:e!#4V]e!yh,e!#4V%9!#4V~!#4VUe!#4Vx8!#4V%:!ySJe!yS~:!#4VTe!#4VJ9!yX,f!#4V1rQ72!s/$oQ2q!yl3iQ2n!yl[i!yl,i!#4V&n!#4V&;!#4V~!#4VIn!#4V6iQ7Q!tv%!#4VtiO2S8<!z%Ji!z%~<!#4VTi!#4VE;!y|,o!#4V:p!#4V]p!yh,p!#4V%=!#4V~!#4VUp!#4Vx<!#4V%>!ySJp!yS~>!#4VTp!#4VJ=!yX,q!#4V1|Q71!s/$yQ2{!yl3sQ2x!yl[s!yl,s!#4V&x!#4V&?!#4V~!#4VIx!#4V6sQ7Q!tv%!#4VtsO2S8@!z%Js!z%~@!#4VTs!#4VE?!y|,y!#4V:z!#4V]z!yh,z!#4V%A!#4V~!#4VUz!#4Vx@!#4V%B!ySJz!yS~B!#4VTz!#4VJA!yX,{!#4V03;Q70!s/$8Q3:!yl230Q37!ylZ30!yl+30!#4V%37!#4V&C!#4V~!#4VH37!#4V530Q7Q!tv%!#4Vs30O2S8D!z%I30!z%~D!#4VS30!#4VEC!y|+38!#4V939!#4V\39!yh,9!#4V%E!#4V~!#4VT39!#4VxD!#4V%F!ySJ9!yS~F!#4VS39!#4VJE!yX,:!#4V1GQ6~!s/$DQ3F!yl3<Q3C!yl[<!yl,<!#4V&C!#4V&G!#4V~!#4VIC!#4V6<Q7Q!tv%!#4Vt<O2S8H!z%J<!z%~H!#4VT<!#4VEG!y|,D!#4V:E!#4V]E!yh,E!#4V%I!#4V~!#4VUE!#4VxH!#4V%J!ySJE!yS~J!#4VTE!#4VJI!yX,F!#4V1SQ6}!s/$PQ3R!yl3IQ3O!yl[I!yl,I!#4V&O!#4V&K!#4V~!#4VIO!#4V6IQ7Q!tv%!#4VtIO2S8L!z%JI!z%~L!#4VTI!#4VEK!y|,P!#4V:Q!$<0\3Q!yh,QQ7vO2S8M!y^~!y^E!$;o33QQ!$;gv8L!#4V%N!ySJQ!yS~N!#4VTQ!#4VJM!yX,R!#4V1\Q6|!s/$YQ3[!yl3TQ3X!yl[T!yl,T!#4V&X!#4V&O!#4V~!#4VIX!#4V6TQ7Q!tv%!#4VtTO2S8P!z%JT!z%~P!#4VTT!#4VEO!y|,Y!#4V:Z!#B-]!$#$+3Z!#B-%Q!#B-~!#B-UZ!#B-xP!#4V%R!ySJ!#~k~R!#4VTZ!#4VJQ!yX,[!#4V1kQ6{!s/$hQ3j!yl3`Q3g!yl[`!yl,`!#4V&g!#4V&S!#4V~!#4VIg!#4V6`Q7Q!tv%!#4Vt`O2S8T!z%J`!z%~T!#4VT`!#4VES!y|,h!#4V:i!#4V]!$#$+3i!#4V%U!#4V~!#4VUi!#4VxT!#4V%V!ySJ!#~k~V!#4VTi!#4VJU!yX,j!#4V1uQ6z!s/$rQ3t!yl3lQ3q!yl[l!yl,l!#4V&q!#4V&W!#4V~!#4VIq!#4V6lQ7Q!tv%!#4VtlO2S8X!z%Jl!z%~X!#4VTl!#4VEW!y|,r!#4V:s!#O^]!$#$+3s!#O^%Y!#O^~!#O^Us!#O^xX!#4V%Z!ySJ!#~k~Z!#4VTs!#4VJY!yX,t!#4V043Q6y!s/$0Q42!yl3wQ3~!yl[w!yl,w!#4V&~!#4V&[!#4V~!#4VI~!#4V6wQ7Q!tv%!#4VtwO2S8\!z%Jw!z%~\!#4VTw!#4VE[!y|+40!#4V941!#B-\41!yh+41!#B-%]!#B-~!#B-T41!#B-x\!#4V%^!ySI41!yS~^!#4VS41!#4VJ]!yX,2!#4V1=Q6x!s/$:Q4<!yl34Q49!yl[!$y-+4!$y-&49!#4V&_!#4V~!#4VH49!#4V544Q7Q!tv%!#4Vs44O2S8`!z%J!$xz}8`!#4VS44!#4VE_!y|,:!#4V:;!#4V];!yh,;!#4V%a!#4V~!#4VU;!#4Vx`!#4V%b!ySJ;!yS~b!#4VT;!#4VJa!yX,<!#4V1JQ6w!s/$GQ4I!yl3@Q4F!yl[@!yl,@!#4V&F!#4V&c!#4V~!#4VIF!#4V6@Q7Q!tv%!#4Vt@O2S8d!z%J@!z%~d!#4VT@!#4VEc!y|,G!#4V:H!#4V]H!yh,H!#4V%e!#4V~!#4VUH!#4Vxd!#4V%f!ySJH!yS~f!#4VTH!#4VJe!yX,I!#4V1RQ6v!s/$OQ4Q!yl3KQ4N!yl[K!yl,K!#4V&N!#4V&g!#4V~!#4VIN!#4V6KQ7Q!tv%!#4VtKO2S8h!z%JK!z%~h!#4VTK!#4VEg!y|,O!#4V:P!#4V]P!yh,P!#4V%i!#4V~!#4VUP!#4Vxh!#4V%j!ySJP!yS~j!#4VTP!#4VJi!yX,Q!#4V1^Q6u!s/$[Q4]!yl3TQ4Z!yl[!$,n+4!$,n&4Z!#4V&k!#4V~!#4VIZ!#4V6TQ7Q!tv%!#4VtTO2S8l!z%J!$,n~l!#4VT!$,nFk!y|,[!#4V:\!#4V]\!yh,\!#4V%m!#4V~!#4VU\!#4Vxl!#4V%n!ySJ\!yS~n!#4VT\!#4VJm!yX,]!#4V1iQ6t!s/$fQ4h!yl3_Q4e!yl[_!yl,_!#4V&e!#4V&o!#4V~!#4VIe!#4V6_Q7Q!tv%!#4Vt_O2S8p!z%J_!z%~p!#4VT_!#4VEo!y|,f!#4V:g!#4V]g!yh,g!#4V%q!#4V~!#4VUg!#4Vxp!#4V%!%khI4g!yS~r!#4VTg!#4VJq!yX,h!#4V1wQ6s!s/$tQ4v!yl3nQ4s!yl[n!yl,n!#4V&s!#4V&s!#4V~!#4VIs!#4V6nQ7Q!tv%!#4VtnO2S8t!z%Jn!z%~t!#4VTn!#4VEs!y|,t!#4V:u!#4V]u!yh,u!#4V%u!#4V~!#4VUu!#4Vxt!#4V%v!ySJu!yS~v!#4VTu!#4VJu!yX,v!#4V05;Q6r!s/$7Q5!%#-24xQ56!yl[x!yl,x!#4V%56!#4V&w!#4V~!#4VH56!#4V6xQ7Q!tv%!#4VtxO2S8x!z%Jx!z%~x!#4VTx!#4VE!%r5+57!#4V958Q5!$#$Z5!%qy+5!%qy&5!$#$'y!yh~!yhEM!yh$!$#$658!yh$!$#$r!x7+qO3S8!%y#I5!%q|}8!%y#T58!#4nJy!yp,!%#F15KQ6q!s/$GQ5J!z+3=Q5!#xVZ5=!z+,=!z+'!#xV'!%y#~!%y#I5!#xV65=!z+$!#xVw5=O2S8!%y#I5=!z%~!%y#T5=!#4nE!%y#+5!#xV:5HQ5I!yh[!#xV+5H!yh'I!yh'}!#4n~!#4nII!yh7H!yh$I!#4nw!%xv&~!ykJ!#xn~~!#4nT!#xnK}!yp,J!#4n1\Q6p!s/$YQ5!$r-25LQ5!$r-Z5L!z+,L!z+'!$r-&90!#4n~!#4nI!$r-65L!z+$!$r-w5LO2S91!z%JL!z%}91!#4nTL!#4nD90!y|,!$r-:5Z!$V~\5!$r-+5Z!$V~$92!y^~!y^E!$V~35Z!$V~w91!#4V$93!ySJ!$r-}93!#4VT!$r-J92!yX,!$r-15gQ6o!s/$dQ5!%xv25_Q5!%xvZ5!#k>+5!#k>&5!%xv&94!#4V~!#4VI!%xv65_Q7Q!tv%!#4Vt_O2S95!z%J!#k>}95!#4VT!#k>E94!y|,!%xv:5e!#4V]!%xv+5e!#4V%6!#4V~!#4VUe!#4Vx5!#4V%7!ySJ!%xv}97!#4VT!%xvJ96!yX,!%xv15oQ6n!s/$lQ5n!yl3hQ5k!yl[h!yl,h!#4V&k!#4V&8!#4V~!#4VIk!#4V6hQ7Q!tv%!#4VthO2S99!z%Jh!z%~9!#4VTh!#4VE8!y|,l!#4V:m!#4V]!&^Z+5m!#4V%:!#4V~!#4VUm!#4Vx9!#4V%;!ySJ!&^E}9;!#4VTm!#4VJ:!yX,n!#4V1yQ6m!s/$vQ5x!yl3qQ5u!yl[q!yl,q!#4V&u!#4V&<!#4V~!#4VIu!#4V6qQ7Q!tv%!#4VtqO2S9=!z%Jq!z%~=!#4VTq!#4VE<!y|,v!#4V:w!#4V]!$xp+5w!#4V%>!#4V~!#4VUw!#4Vx=!#4V%?!ySJ!$x[}9?!#4VTw!#4VJ>!yX,x!#4V065Q6l!s/$1Q64!yl3zQ60!yl[!&#d+5z!#4V%60!#4V&@!#4V~!#4VH60!#4V6zQ7Q!tv%!#4VtzO2S9A!z%J!&#y}9A!#4VTz!#4VE@!y|+61!#4V962Q63!yhZ62!yh+62!yh'3!yh'B!#j~~!#j~H63!yh662!yh$3!#j~v9A!#4n%C!ykI62!yk~C!#4nS62!#4nJB!yp,4!#4n1CQ6k!s/$?Q6B!z+39Q6>!z+[!&#|+69!z+'>!z+'D!#4n~!#4nI>!z+79!z+$>!#4nv69O2S9E!z%J!&$9}9E!#4nS69!#4nE!'6x+6?!#4n:@Q6A!yh[!$y0+6!$y0&6A!yh'F!#4n~!#4nIA!yh7@!yh$A!#4nwE!#4n%G!ykJ!$y3}9G!#4nT@!#4nJF!yp,B!#4n1LQ6j!s/$IQ6K!z+3DQ6H!z+[D!z+,D!z+'H!z+'H!#4n~!#4nIH!z+7D!z+$H!#4nwDO2S9I!z%JD!z%~I!#4nTD!#4nEH!y|,I!#4n:J!$I~\6J!yh,J!$I~$9J!y^~!y^D!$I~46J!$I~w9I!#4V%K!ySJJ!yS~K!#4VTJ!#4VJJ!yX,K!#4V1UQ6i!s/$RQ6T!yl3NQ6Q!yl[N!yl,N!#4V&Q!#4V&L!#4V~!#4VIQ!#4V6NQ7Q!tv%!#4VtNO2S9M!z%JN!z%~M!#4VTN!#4VEL!y|,R!#4V:S!#4V]S!yh,S!#4V%N!#4V~!#4VUS!#4VxM!#4V%O!ySJS!yS~O!#4VTS!#4VJN!yX,T!#4V1\Q6h!s/$YQ6!$;v26VQ6!$;vZ6V!yl,V!#4V&!$;v'P!#4V~!#4VI!$;v66VQ7Q!tv%!#4VtVO2S9Q!z%JV!z%~Q!#4VTV!#4VEP!y|,!$;v:6!&-~]6!$;v+6!&-~%9R!#4V~!#4VU!&-~x9Q!#4V%S!ySJ!$;v~S!#4VT!$;vKR!yX,!$;v16dQ6g!yc3]Q6!$;mZ6]!yc,]!#4M&!$;m'T!#4M~!#4MI!$;m66]Q7Q!tv%!#4Mt]O2S9U!yxJ]!yx~U!#4MT]!#4MET!ys,!$;m:6eQ6f!yh[!$;m+6e!yh'f!yh'V!#]E~!#]EIf!yh7e!yh$f!#]EwU!#4e%W!ykJ!$<,~W!#4eT!$<,KV!yp,g!#4e+!s$aQ11g013ES9X!z\$1>Q1NQ1OQ1PQ1UQ1Wg0155Q7h!ts,S9YO8Q11Q!sY'mQ1rQ1uQ1xQ1{Q20Q!sG228Q2:Q2>Q2@Q2B!sG7OQ2PQ2R!sG$S!sG7ZQ2]Q2`!sG$b!sG7iQ2jQ2k!sG$m!sG7sQ2u!sh'w!sG630Q33Q34Q2@Q36!sG7<Q3@Q3A!sG$!u<73IQ3JQ3MQ1xQ3N!sG7TQ3U!ts&3W!sG7`Q3cQ3d!sG$f!sG7lQ3mQ3o!t1$p!sG7wQ3yQ3{!sh$}!sG644Q45Q46Q2@Q48!sG7@Q4C!sh&4E!sG7KQ4L!sh'M!sG7TQ4VQ4W!sG$Y!sG7_Q4`Q4b!sG$d!sG7nQ4o!yG&4r!sG7xQ4yQ4{Q4~Q51Q54!sG35=Q5>Q5AQ5DQ5E!sG7LQ5MQ5NQ1xQ5QQ5V!sG4_Q5a!sG'b!sG7hQ5iQ2@!sG$j!sG7qQ5s!sG't!sG7zQ5{Q5|Q5}Q5~!sG669Q6:Q6;Q6<Q6=!sG7DQ6E!w1&1UQ6F!sG4NQ6P!ws&2B!sG7VQ6W!x]&2S!sG+!sD']Q6^Q6_Q6`Q6aQ6b!sD$O2!s$_eo").
Qed.

  (* [comment removed for export] *)
  Lemma astat_cells :
       rw_cells asegs m 0x65b710 [C4 (Z_to_bv 64 (V 44%nat))]
    /\ rw_cells asegs m 0x67ba28 [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells asegs m 0x67ba48 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
    /\ rw_cells asegs m 0x16a4a0 [C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m 0xd4f90 [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells asegs m 0xd1b58 [C8 dso])
    /\ rw_cells asegs m 0x67beb0 [C8 (Z_to_bv 64 0)] /\ rw_cells asegs m 0xd4708 [C8 (Z_to_bv 64 0xd4620)]
    /\ rw_cells asegs m 0xd4620 stdin_cells
    /\ rw_cells asegs m 0xd4618 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells asegs m 0xd4528 [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells asegs m 0xd5e10 [C4 (Z_to_bv 64 1)]
    /\ rw_cells asegs m 0xd4f40 [C8 (Z_to_bv 64 1)]
    /\ rw_cells asegs m 0xd5eb0 [C8 (Z_to_bv 64 0)].
  Proof.
    repeat match goal with |- _ /\ _ => split end.
    - mf V m HM (MCell (ZLit 6666000) 4 (ZV 44)) H. exact H.
    - aimg V m HM 0x67ba28 [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6797896) 1 (ZLit 1)) H. aimg V m HM 0x67ba49 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
      exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
      apply (proj2 (rw_cells_app asegs m 0x67ba48 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
    - aimg V m HM 0x16a4a0 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0xd4f90 [C1 (Z_to_bv 8 0)] H. exact H.
    - exists (Z_to_bv 64 0xd1b58). aimg V m HM 0xd1b58 [C8 (Z_to_bv 64 0xd1b58)] H. exact H.
    - aimg V m HM 0x67beb0 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0xd4708 [C8 (Z_to_bv 64 0xd4620)] H. exact H.
    - unfold stdin_cells. aimg V m HM 0xd4620 [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 0xc1adc); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 0xc1b08); C8 z64; C8 (Z_to_bv 64 0xc1c20); C8 (Z_to_bv 64 0x67c2d0); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)] H. exact H.
    - aimg V m HM 0xd4618 [C8 (Z_to_bv 64 RSTDOUT)] H. exact H.
    - aimg V m HM 0xd4528 [C8 (Z_to_bv 64 RSTDERR)] H. exact H.
    - mf V m HM (MCell (ZLit 876048) 8 (ZLit 72340168526266369)) H. eapply (rw_C8_C4 _ _ _ _ (Z_to_bv 64 0x01010100)); [exact H| apply bytes_eq_of_unsigned; vm_compute; reflexivity].
    - mf V m HM (MCell (ZLit 872256) 8 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 876208) 8 (ZLit 0)) H. exact H.
  Qed.
End HandoffFacts.
Section HandoffFacts2.
  Variables (V : nat -> Z) (m : word -> option byte).
  Hypothesis HM : Forall (mfact_ok asegs V m) asan_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  (* [comment removed for export] *)
  Notation usp := (32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat)).
  (* [comment removed for export] *)
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.

  Lemma tid_range : 1 <= V 44%nat <= 4194303.
  Proof. clear HAT. pf V HP (PVar 44 1 4194303) H. exact H. Qed.

  Lemma sh_sub0 : forall base len lo hi,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= lo -> lo <= hi -> hi <= base + len -> 0 <= base -> base + len <= 2^64 ->
    shadow_bytes m lo hi (fun _ => 0).
  Proof.
    clear HAT. intros base len lo hi Hz H1 H2 H3 H4 H5. split; [lia|]. split; [lia|]. intros s Hs.
    replace s with (base + (s - base)) by lia. apply Hz. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma harness_sh_init : harness_invA m.
  Proof.
    clear HAT. unfold harness_invA, u2_tabsh, ver_sh.
    split. {
      split. { apply (sh_sub0 _ _ _ _ (sh_tab1 V m HM)); lia. }
      split. { apply (sh_sub0 _ _ _ _ (sh_tab2 V m HM)); lia. }
      split. { apply (sh_sub0 _ _ _ _ (sh_tab3 V m HM)); lia. }
      split. { exact (sh_tab4 V m HM). }
      split. { apply (sh_sub0 _ _ _ _ (sh_tab5 V m HM)); lia. }
      split. { exact (sh_tab6 V m HM). }
      split. { apply (sh_sub0 _ _ _ _ (sh_tab7 V m HM)); lia. }
      split. { exact (sh_tab8 V m HM). }
      split. { apply (sh_sub0 _ _ _ _ (sh_tab9 V m HM)); lia. }
      apply (sh_sub0 _ _ _ _ (sh_tab10 V m HM)); lia. }
    split. { exact (sh_tab11 V m HM). }
    split. { apply (sh_sub0 _ _ _ _ (sh_tab12 V m HM)); lia. }
    exists (repeat (Z_to_bv 8 0) (Z.to_nat 262144)). apply (img_zero_chunk V m HM 0x60ac80 262144); [vm_compute; reflexivity| apply rwz_fast; [lia | lia | lia | vm_cast_no_check (eq_refl true)]| lia| lia| lia].
  Qed.

  (* [comment removed for export] *)
  Lemma rodata_sh0_init' : rodata_sh0 m.
  Proof.
    clear HAT. unfold rodata_sh0.
    replace (shad 0x10000) with 2147459072 by reflexivity. replace (shad 0x22740) with 2147468520 by reflexivity.
    split. { apply (sh_sub0 _ _ _ _ (sh_zero1 V m HM)); lia. }
    mf V m HM (MWr (ZLit 2147459072) 842752) W. eapply wr_at_sub'; [exact W| lia| lia| lia].
  Qed.

  (* [comment removed for export] *)
  Lemma rclean_stdout_buf_init : rclean m RBstdout.
  Proof.
    clear HAT. unfold RBstdout, rclean, shclean. cbn [r_lo r_hi r_rlo r_rhi].
    mf V m HM (MWr (ZLit 2147459072) 842752) W.
    replace (shad 0x67bec0) with 2148300760 by reflexivity. replace (shad 0x67c300) with 2148300896 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148300761 2148300889 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero5 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma rclean_stage_init : rclean m RSTG.
  Proof.
    clear HAT. unfold RSTG, rclean, shclean. cbn [r_lo r_hi r_rlo r_rhi].
    mf V m HM (MWr (ZLit 2147459072) 842752) W.
    replace (shad 0x5fac40) with 2148234632 by reflexivity. replace (shad 0x60ac80) with 2148242832 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148234632 2148242832 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero4 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma astg_init : ASTG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "##nDp%1p%2p%3p'2g00;1g00;eS10g000mS11g001PS12g001nS13Q!s%$g002SS14O1O1O1S15O1S16O1S17O1S18Q18g00<`S19g007TS1:p,1mg015RS1;g00MVS1<g00N6S1=g00OXS1>g017CS1?f0O2g00R8S1@Q1=O1O3O4i202sjpB0120g00V^S1AQ17g00V8S1BQ16g00ECS1CO2S1DQ1?O3S1Eg0198Q1?g019WS1Fg00>CS1GQ!uB'!s%C5!u['H!s/%!s$3S1IO1S1Jg01:7S1Kg000OS1LQ1IQ1Lg00L4S1MQ1Lf0g00[[S1NQ1JO1S1OO3i211z!uJ$1Q1KQ!s\'Q!sW$Q1If0O3!sE%g00YJS1P!s>%O2S1QQ1Og01:US1R!s]$@g00cLS1SO1Q10Q1SO1g00d8S1TQ1L!s3%VS1U!s3'e4S1Vg00eXS1W!s;'fCS1Xg00fbS1YQ1Yg00gBS1Zg00gbS1[!uJ%hMS1\!tY$!w4$]g00i0S1^Q!s<&!to$_O4g00iWS1`O7g00j7Q!t6&Q1ZO2S1ag00jYf0f2Q1Pg00A8S1bg00YdS1cO2S1d!v#$bg00kKf0f2O2Q1cO3dg00l7!tM%f!y3$S1ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4g00U<S1fQ1C!t}$f0i257__arith!sI$5S1gO2O6Q1NQ1?O1g01;3O6O3Q1Mg0000S1hQ1?Q1JO3S1i!x-$hQ1J!s+$9Q!{Y%Q!z$1g00>aS1j!s4$j!s@-jQ!s;0j!s%43Q!|}'!s$?S1k!s51lQ1<Q1=Q1>f0Q!|?$Q1Df0O3O2Q!|k061n!z#$6!u>1MQ1hf0!uZ$!sE'P!sE%!}Y$S7!sx$!s~&!v%&mO2S1ng01<j!s>0oO6!sw%Q1n!s9&pQ1pg01=LS1q!x>$0!ta$p-0i272cspB1127S1r!{x%!wK$>GS1s!sP-!sA$!s4%O1S1tg01>np-0!s%%g01?LS1uO4S1vO4S1w!wc,O2Q1qQ11Q12Q1HO1S1xO1S1yg0038Q!#4z$zpB1!xZ${!tn$r!s5'|!tE${O1S1}Q1s!sC%!tt'Q1wO4S1~!t9%O1!t5$!tY$jS20O1Q1{Q1|!sq&21!u8&20!u8$22!sv${Q1|Q1}Q1~O4S23Q19g01@iS24!sR'Q21!si'5!sY$!s=+Q22Q23O4S26g01AVS27Q25Q!s4$BLS28!sR03Q28!t>'~!s2$!uB%w!s2$!w--vg01CC!s1$ug01D4O3O4!s$&3Q19O4Q1:g01DeS29!t1+1:O2O8!{s$29Q1{!w@%O8Q1l!s7$LQ1lO2!zf+!z8$mO2S2:!z`,!sD-n!sD&;!sD-24!sD$!ty%!s-'i281l!yW$8S2<i291a!s4$9S2=!vM$=Q2<!wA$!s[$s!sf3Q1tQ1tO4S2>O4S2?Q27Q2=Q2?!v5$!sc$2>!vA-!s^-g01EQS2@!zV,!vB'<!sI%2:Q2;!u,$hQ18Q1=i2:2b!{U%:S2A!s/$6S2B!tf$hQ2A!|H%!tw&!tN$1MQ18O1!u8'O4S2CO4S2D!tw$BQ2D!tk$!sc$2C!s2$!s^+!tR$!v]&!th&!w?%ng01F@!~Y+!}#$Fk!tH&nQ1Jf0O6Q1mQ!x<&8!wT$O!wq+!s-+!xo%!s9/O2O:O;i2;5lemmapB012;f0g01GZ!#6+'l!t&$yg00<ES2EQ1fQ1lg00LlS2FQ1xf0O2S2GO2g012ES2HQ2Gg00DfS2I!sd$NQ1n!t:$2!sJ$IGS2J!#3y&hQ!sx'Q!ss%2O2S2KO2S2LQ2HQ2KQ!sl'f0O1O2S2MO2O2!#5P$f0!v@$oO6!sm3!sP$NO2!sj$N!sj'OO2S2OO2O2Q2J!{M$OQ1L!sb33O2S2P!sb&P!sb%!u[%Q!tI+1f0Q1IQ1RQ1Ig01IcS2RQ2EQ!u+,!t:$SO2!s<1I!vZ$1JJS2T!#;-&S2U!v;%S2Vg01Jg!sV$S!s\2Q1Lf0i2<1x!tO$<!u/$TQ1Cf0!tb&<S2WQ1IO1S2XO1S2YO2S2Z!w:$KP!st$LQ1Pp-0Q2LO2Q1M!s1%Q2LO3eO3g01L6S2[!v6$!tI$1Lf0!t;&!s4$Q1Lg01L[Q2Hf1f0O2O1i2=1y!sJ$=!sP'KQ2KQ!#AL$2KO2Q2OQ2Zg01M!#3_$!s%12I!t4/!s19!sJ$!s%$P!tP%M_!t[+NBQ2I!t[&4O2i2>1m!s]$>!#;b&l!s%$!#C'$lO2Q1OQ2Yg01NfS2\!zE$!t]+N!s%$!t]9h!sj'!zF&!s>'JQ2XQ2!#BA$!sr+F!sa0NQ2Wg01OK!yH$IQ1QO<S2]O<OBO<O6f0O4Q2VQ2RQ1i!#E=&!#@n$Q2UO3S2^Q2[!t+'!#3y&N!#:w+hQ1hg01P8!sc+f1!sI$!tx$3!sZ%!vB$3g01PU!vM&3!w}01?!tC+!u_'!s4$O2!uZ']O<S2_f5O4S2`Q2^g01Q8S2a!s[&!#C=$!s['S2bg01Q]!{J,cg01R?!{t$H!s<'!u#&2UQ1IO3!|:%1f!vB$C!sD0CO3!|/%d!s5$LQ1gi2?2z0pB212?i2@2H!s2%@i2A4cstr!s4$AS2ei2B2E!sC%Bi2C3Ha!s3%CO2!#3>$!|v3!t}$f!#3+'yQ1BQ1xQ!~q$1y!td$zp,1mf0O1g01RYS2gQ17O1!vq&9g01S;!#6>$V!#M{$09;S2h!#EP&!#E,-!#DK02iQ!#Lv;j!#Eo<!sP54!su%jO1S2!t10!s$?S2lp,2HMQ!#I\,ZDg004;S2mQ!s%%1bf0g00UXS2nQ!s%-g00Z`g00[>S2of1Q2iO2Q2oQ2l!z+$2!sO+i2D1fi2E1wi2F1vi2G1ci2H3lo'i2I3hi'n0112D00093012912E12F2!s1%6!s9=612G2112H12I!sA'!s-3!wg$DQ2hO3!#K~$Q2PQ!{5$Q!{0'2bQ2cQ!z$,LQ1@Q!#O$01TjQ1Lf!|'$!#Nz&1UH!#Mb+XQ1Y!s%$Zg01UlS2p!sB7Q1V!s=9!#7&$!#3[$lO2S2qQ1^g01V!}P%4O2S2rO4Q1`O7!skA2rg01W3S2sg00lV!s9$qQ1_O3S2t!sh&O7Q2gQ1YO1Q!tv]!x]$1^Q!tfLQ2s!sa'lO2!tY+O8Q1aQ1e!#PB$!#P6$!#P,$i2J4__x1!x1$JQ!#=N,f0O2Q2Hf0Q!}m'!s?$2i!wh$2Hf1!t2%2!#Hj$pB112Jf0!#>,%8O2f5O!t9%5!#3V$!#3P$!#3H$!#3?$O:f3g01WZf3O1O6i2K2Ha!sA$K!s+'0!s+'9g01YJ!#3Q$!#7|%2^Q2_f1O4S2u!z&?!z#1Q!#U|%!y{'!yFH!#Y=I!#RH02jO!~~Hv!xS&q!xS+!wr9!wE$v!z{$f0!vxAQ!v0&!sl%BS2wQ!vB}2tQ!#X`+!#\_L!#UR3!#6RNx!{D+!vL@fQ2x!vLF!#7A+1[Bg01\hg01^!#\F$Q:S2yQ!s%~!s%~!s%%g00QY!vsE!s$~1O1g01_jS2zg0155Q1lQ2vO2O1Q2zQ1IO1O4!#90$O6!zg~1]!|vL1C!|vI!#\3/fQ2Mg00m\!{m'!#>o%{!s6$HO1S2|O2S2}!#N%&!#d:0fQ2QQ!sC+1!v#@g011]Q2{Q2|!#Mj$1CQ2{O2!u2&!s</}!#7I,000!sH'{O2S2~g00]aS30g012a!sv%f!#BQ$!sW$012KQ2~Q3!s]+!st/12K!#3@eg00m9!#;:,!u<$xO3!~>J}!wl,i2L6__sat1!s6$Li2M!s6%!s_%M!x4=O!#Q'$Q2w!#d8$nQ1oO6O8O2i2N1H!sM$NQ1?f0O6i2O1E!s8$O!#d--;!#ZZ,?Q1E!#bW0eO4o").
Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1_init : atx_cells1 m.
  Proof.
    clear HAT. unfold atx_cells1, AATX, AATX_CALL, ACOV_HOOK.
    repeat match goal with |- context [(6797320 + ?b)%Z] => let v := eval vm_compute in (6797320 + b)%Z in change (6797320 + b)%Z with v end.
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - aimg V m HM 0x67b808 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0x67b80c [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6797328) 4 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 6797336) 8 (ZLit 6797344)) H. exact H.
    - aimg V m HM 0x67b820 [C8 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6797352) 8 (ZLit 771780)) H. exact H.
    - mf V m HM (MCell (ZLit 6797608) 8 (ZLit 507616)) H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1w_init : atx_cells1w m.
  Proof.
    clear HAT. split; [exact atx_cells1_init|]. unfold AATX. split.
    - aimg V m HM 0x67b830 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0x67b930 [C8 (Z_to_bv 64 0)] H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma aincb_init : rw_cells asegs m AAEF_INCB [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. unfold AAEF_INCB. aimg V m HM 0x60ac54 [C1 (Z_to_bv 8 0)] H. exact H. Qed.
  Lemma alibc_init : exists cdt thr sec tm1, rw_cells asegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
  Proof.
    clear HAT. unfold ALIBC.
    mf V m HM (MCell (ZLit 6797896) 1 (ZLit 1)) H. aimg V m HM 0x67ba49 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
    exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
    apply (proj2 (rw_cells_app asegs m 0x67ba48 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
  Qed.

  (* [comment removed for export] *)
  Lemma atrun_cells0_init' : rw_cells asegs m 0x60ac50 [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. aimg V m HM 0x60ac50 [C1 (Z_to_bv 8 0)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma stage2_word_init : bytes_at asegs m (usp + -8) (le8 z64).
  Proof.
    clear HAT. mf V m HM (MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8))) 8 (ZLit 0)) H.
    apply rw_cells_bytes_at in H. cbn [cells_bytes cbytes app] in H. rewrite app_nil_r in H. exact H.
  Qed.


  (* [comment removed for export] *)
  Lemma stack_shclean_init : forall lo hi RLO RHI,
    ATOP <= RLO -> RLO <= lo -> lo < hi -> hi <= RHI -> hi + 8 <= KEND -> RHI <= KEND -> RLO mod 64 = 0 -> RHI mod 64 = 0 ->
    shclean m lo hi RLO RHI.
  Proof.
    intros lo hi RLO RHI H1 H2 H3 H4 H5 H5' H6 H7. unfold KEND in *.
    (* [comment removed for export] *)
    pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    mf V m HM (MWrS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))) W0.
    mf V m HM (MZeroS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))) ZW.
    assert (W : wr_at asegs m (shad ATOP) (17594333495296 - shad ATOP)).
    { rewrite shad_div. unfold AsanEmbed.ASHOFF. eapply wr_at_sub'; [exact W0| | |]; clear - HAT P0 P6 P10; Z.div_mod_to_equations; lia. }
    assert (ZR : forall i, 0 <= i < 17594333495296 - shad ATOP -> m (wa (shad ATOP + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi. rewrite shad_div in Hi |- *. unfold AsanEmbed.ASHOFF in Hi |- *.
      match goal with |- m (wa ?a) = _ =>
        replace a with (4096 * V 0%nat + 512 * V 10%nat + 2146402304 + (a - (4096 * V 0%nat + 512 * V 10%nat + 2146402304))) by (clear; lia) end.
      apply ZW. clear - HAT P0 P6 P10 Hi. Z.div_mod_to_equations. lia. }
    clear W0 ZW.
    split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m (shad lo) (shad (hi - 1) + 1) (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ ZR); rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia.
    - unfold hull64, Shadow.KEND. repeat split; lia.
    - eapply wr_at_sub'; [exact W| ..]; rewrite !shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia.
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.
End HandoffFacts2.
(* a worker : argv[0] / argv[1]'s pointer words now come from asan_argv_facts r (AS/MainFactsAsan
   ; r = the kernel build's rseq bit, amain_at's argv-facts conjunct), not from asan_mem_facts. *)
Section ArgvPtrs727.
  Variables (V : nat -> Z) (m : word -> option byte) (r : Z).
  Hypothesis HAF : Forall (mfact_ok asegs V m) (asan_argv_facts r).
  Notation usp := (32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat)).

  Lemma argv_ptrs_init :
       bytes_at asegs m (usp + 8) (word_to_le_bytes 8 (Z_to_bv 64
         (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat)))))
          + (472 + 32 * r))))
    /\ bytes_at asegs m (usp + 16) (word_to_le_bytes 8 (Z_to_bv 64
         (Z.b2z ((1 mod two64) <? (V 1%nat mod two64))
          * (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 3%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat))))))
             + (473 + 32 * r))))).
  Proof.
    unfold asan_argv_facts, argv0_z, argv1_z, usp_z in HAF.
    apply Forall_cons_iff in HAF as [H0 HAF]. apply Forall_cons_iff in HAF as [H1 _].
    cbn [mfact_ok zv cellw] in H0, H1. split; [exact H0| exact H1].
  Qed.
End ArgvPtrs727.
(* [comment removed for export] *)
Lemma firstn_add_split : forall {A} (a b : nat) (l : list A), firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  intros A a b l. revert l. induction a as [|a IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn; [destruct b; reflexivity| f_equal; apply IH].
Qed.

Lemma bytes_at_agree : forall (m m' : word -> option byte) a bs,
  bytes_at asegs m a bs -> (forall z, a <= z < a + Z.of_nat (length bs) -> m' (wa z) = m (wa z)) -> bytes_at asegs m' a bs.
Proof.
  intros m m' a bs (A & B & H) AG. split; [exact A|]. split; [exact B|]. intros i Hi.
  unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. apply (H i Hi).
Qed.

(* a worker : the strings block of 's entry block (StackLayout.build_stack_bytes): the argv and
   envp strings, the exec name, its NUL and an 8-byte zero slot, from Lib/InitMem's str_base up to the stack VMA's
   end [ed_top draw]. *)
Section StringBlock.
  Variables (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw) (m : word -> option byte).
  Notation usp := (bv_unsigned sp).
  Notation top := (ed_top draw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation m0 := (wrap_mem inp mbase ph entry sp draw).
  Definition SBLK : list byte :=
    flatten_strings argv ++ flatten_strings envp ++ execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8.
  Notation SB := (str_base top argv envp execfn).

  Lemma SBLK_length : Z.of_nat (length SBLK) = lsb argv envp execfn + 8.
  Proof.
    unfold SBLK. rewrite !length_app, repeat_length. cbn [length]. rewrite lsb_eq.
    pose proof (flatten_strings_length argv). pose proof (flatten_strings_length envp). lia.
  Qed.

  Lemma SBLK_end : SB + Z.of_nat (length SBLK) = bv_unsigned top.
  Proof. rewrite SBLK_length. unfold str_base. lia. Qed.

  Hypothesis G : geom_ok (kb_rseq (in_kernel inp)) sp top argv envp execfn.
  Hypothesis IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= 2^64.
  Hypothesis T8 : bv_unsigned top mod 8 = 0.
  (* [comment removed for export] *)
  Hypothesis HID : forall z, SB <= z < SB + Z.of_nat (length SBLK) -> m (wa z) = m0 (wa z).

  Lemma SBLK_at : bytes_at asegs m SB SBLK.
  Proof.
    eapply bytes_at_agree; [| exact HID].
    pose proof (init_stack_bytes asegs inp mbase ph entry sp draw IMGHI) as B.
    change (entry_stack_image inp mbase ph entry sp draw) with
      (build_stack_bytes (launch_auxv inp sp mbase) ph entry sp top argv envp execfn (in_uid inp) (in_gid inp) (in_hwcap inp) draw) in B.
    rewrite build_stack_bytes_eq in B.
    do 9 (apply bytes_at_app in B; destruct B as [_ B]).
    unfold SBLK. eapply bytes_at_eqa; [exact B|].
    rewrite !length_le8, !u64s_length, argv_ptrs_length, envp_ptrs_length, auxv_words_length, !repeat_length.
    rewrite at_random_bytes_split, length_app, !length_le8.
    change (la_rseq (launch_auxv inp sp mbase)) with (kb_rseq (in_kernel inp)).
    pose proof (pad_len_eq _ _ _ _ _ _ G) as PL. pose proof (head_len_eq (kb_rseq (in_kernel inp)) argv envp) as HL.
    unfold str_base. unfold argc, envc in HL. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma arg_string : forall i s, nth_error argv i = Some s ->
    exists off, nth_error (str_ptrs SB argv) i = Some (SB + off) /\ 0 <= off /\
      let P := SB + off in
      let k := (- (P + Z.of_nat (length s) + 1)) mod 8 in
      exists slack : list byte, zlength slack = k /\ P + Z.of_nat (length s) + 1 + k <= bv_unsigned top - 8
        /\ bytes_at asegs m P (s ++ Z_to_bv 8 0 :: slack).
  Proof.
    intros i s Hn. destruct (str_ptrs_nth argv SB i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists off. split; [exact Hp|]. split; [exact Ho|]. cbv zeta.
    pose proof SBLK_length as SL. pose proof (lsb_eq argv envp execfn) as LE.
    pose proof (total_arg_bytes_nonneg envp) as TE.
    set (k := (- (SB + off + Z.of_nat (length s) + 1)) mod 8).
    assert (Hk : 0 <= k < 8) by (subst k; Z.div_mod_to_equations; lia).
    assert (FIT : SB + off + Z.of_nat (length s) + 1 + k <= bv_unsigned top - 8).
    { subst k. unfold str_base in *. Z.div_mod_to_equations. lia. }
    exists (firstn (Z.to_nat k) (skipn (Z.to_nat off + (length s + 1)) SBLK)).
    assert (LS : (Z.to_nat off + (length s + 1) + Z.to_nat k <= length SBLK)%nat) by (unfold str_base in FIT; lia).
    split. { unfold zlength. rewrite firstn_length, length_skipn. lia. }
    split; [exact FIT|].
    pose proof (bytes_at_slice asegs m SB SBLK (Z.to_nat off) (length s + 1 + Z.to_nat k) SBLK_at ltac:(lia)) as B.
    rewrite Z2Nat.id in B by lia. rewrite firstn_add_split in B. rewrite skipn_skipn in B || rewrite <- skipn_add in B || idtac.
    eapply bytes_at_ext; [exact B|].
    replace (length s + 1 + Z.to_nat off)%nat with (Z.to_nat off + (length s + 1))%nat by lia.
    replace (firstn (length s + 1) (skipn (Z.to_nat off) SBLK)) with (s ++ [Z_to_bv 8 0]); [rewrite <- app_assoc; reflexivity|].
    (* [comment removed for export] *)
    symmetry. unfold SBLK. rewrite skipn_app, firstn_app.
    pose proof (flatten_strings_length argv) as FL.
    rewrite Hf. rewrite length_skipn.
    replace (length s + 1 - (length (flatten_strings argv) - Z.to_nat off))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r.
  Qed.
End StringBlock.
(* [comment removed for export] *)
(* [comment removed for export] *)
End CANSEC4.
Ltac lit_divs := repeat match goal with |- context [?a / ?b] =>
  let v := eval vm_compute in (a / b) in lazymatch v with Zpos _ => change (a / b) with v | Z0 => change (a / b) with v end end.

Section CANSEC5. Context {rc : runConstT}.
Section VisRng.
  Variables (lz : list (word * word)) (AL : word -> Prop) (V : nat -> Z).
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V asan_vis) p -> AL p.
  (* [comment removed for export] *)
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.

  (* [comment removed for export] *)
  Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof.
    clear A0I HP HAT. intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.

  Lemma vis_rng_gen : forall b n lo len,
    In (pagedown b, pageup (b + n)) (allow_of 2147450880 V asan_vis) ->
    b <= lo -> lo + len <= b + n -> 0 <= lo -> lo + len <= 2^64 ->
    rng (fp_ok lz AL) lo len.
  Proof.
    clear HP HAT. intros b n lo len HIN H1 H2 H3 H4. apply rng_fp_ok_allowed; [lia| lia|].
    intros p (z & Hz & ->). pose proof (page_base_of_val z ltac:(lia)) as PV.
    apply A0I; [rewrite PV; Z.div_mod_to_equations; lia|].
    exists (pagedown b, pageup (b + n)). split; [exact HIN|]. cbn [fst snd]. rewrite PV. unfold pagedown, pageup.
    Z.div_mod_to_equations. nia.
  Qed.

  (* [comment removed for export] *)
  Lemma allow_in_app : forall k bn, nth_error asan_vis k = Some bn ->      (* [comment removed for export] *)
    In (pagedown (zv V (fst bn)), pageup (zv V (fst bn) + zv V (snd bn))) (allow_of 2147450880 V asan_vis)
    /\ In (pagedown (2147450880 + zv V (fst bn) / 8), pageup (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8)) (allow_of 2147450880 V asan_vis).
  Proof.
    clear A0I HP HAT. intros k bn Hk. unfold allow_of. split; apply in_flat_map; exists bn; split; try (eapply nth_error_In; exact Hk); cbn; tauto.
  Qed.

  Lemma vis_rng : forall k bn lo len, nth_error asan_vis k = Some bn ->
    zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2^64 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros k bn lo len Hk H1 H2 H3 H4. eapply vis_rng_gen; [exact (proj1 (allow_in_app k bn Hk))| lia| lia| lia| lia]. Qed.

  Lemma vis_rng_sh : forall k bn lo len, nth_error asan_vis k = Some bn ->
    2147450880 + zv V (fst bn) / 8 <= lo -> lo + len <= 2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8 -> 0 <= lo -> lo + len <= 2^64 ->
    rng (fp_ok lz AL) lo len.
  Proof.
    clear HP HAT. intros k bn lo len Hk H1 H2 H3 H4.
    eapply (vis_rng_gen (2147450880 + zv V (fst bn) / 8) ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8));
      [| lia| lia| lia| lia].
    replace (2147450880 + zv V (fst bn) / 8 + ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8)) with (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8) by lia.
    exact (proj2 (allow_in_app k bn Hk)).
  Qed.

  (* [comment removed for export] *)
  Lemma rng_image : forall lo len, 0x10000 <= lo -> lo + len <= 0x67e000 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros lo len H1 H2. eapply (vis_rng 11); [reflexivity| cbn; lia| cbn; lia| lia| lia]. Qed.
  Lemma rng_image_sh : forall lo len, 0x7fffa000 <= lo -> lo + len <= 0x800c7bf8 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros lo len H1 H2. eapply (vis_rng_sh 11); [reflexivity| cbn; lit_divs; lia| cbn; lit_divs; lia| lia| lia]. Qed.
  Lemma rng_stackside : forall lo len, ATOP <= lo -> lo + len <= 2^47 -> rng (fp_ok lz AL) lo len.
  Proof.
    intros lo len H1 H2. atop_facts. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    eapply (vis_rng 12); [reflexivity| cbn; lia| cbn; lia| lia| lia].
  Qed.
  (* [comment removed for export] *)
  Lemma rng_stackside_sh : forall lo len, shad ATOP <= lo -> lo + len <= 17594333495296 -> rng (fp_ok lz AL) lo len.
  Proof.
    intros lo len H1 H2. atop_facts. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    rewrite shad_div in H1. unfold AsanEmbed.ASHOFF in H1.
    eapply (vis_rng_sh 12); [reflexivity| cbn -[Z.div Z.mul Z.add]; Z.div_mod_to_equations; lia| cbn -[Z.div Z.mul Z.add]; Z.div_mod_to_equations; lia| lia| lia].
  Qed.
  (* [comment removed for export] *)
  Lemma rng_fake : forall (P393 : 4096 <= 4096 * V 377%nat /\ 4096 * V 377%nat + 11571200 <= ATOP),
    rng (fp_ok lz AL) (4096 * V 377%nat) 11571200 /\ rng (fp_ok lz AL) (shad (4096 * V 377%nat)) (shlen 11571200).
  Proof.
    clear HP HAT. intros P393. atop_facts. split.
    - eapply (vis_rng 3); [reflexivity| cbn; lia| cbn; lia| lia| lia].
    - rewrite shad_div. unfold shlen, AsanEmbed.ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
      eapply (vis_rng_sh 3); [reflexivity| cbn -[Z.div Z.mul]; lia| cbn -[Z.div Z.mul]; Z.div_mod_to_equations; lia| lia| Z.div_mod_to_equations; lia].
  Qed.
  Lemma rng_dtls : forall (P310 : 4096 <= 4096 * V 310%nat /\ 4096 * V 310%nat + 4096 <= ATOP), rng (fp_ok lz AL) (4096 * V 310%nat) 4096.
  Proof. clear HP HAT. intros P310. atop_facts. eapply (vis_rng 4); [reflexivity| cbn; lia| cbn; lia| lia| lia]. Qed.
  Lemma rng_empty : forall b, 0 <= b <= 2^64 -> rng (fp_ok lz AL) b 0.
  Proof. clear A0I HP HAT. intros b Hb. apply rng_fp_ok; [lia| lia|]. intros z Hz. lia. Qed.
End VisRng.
(* [comment removed for export] *)
(* a worker : ArgPack over 's strings block (StringBlock above): the same conclusion per argv
   string, with SB = Lib/InitMem's str_base of the stack VMA's end. *)
Section ArgPack.
  Variables (V : nat -> Z) (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw)
            (m : word -> option byte).
  Notation usp := (bv_unsigned sp).
  Notation top := (ed_top draw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation SB := (str_base top argv envp execfn).
  Hypothesis HM : Forall (mfact_ok asegs V m) asan_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) asan_pure_facts.
  Hypothesis G : geom_ok (kb_rseq (in_kernel inp)) sp top argv envp execfn.
  Hypothesis IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= 2^64.
  Hypothesis T8 : bv_unsigned top mod 8 = 0.
  Hypothesis THI : bv_unsigned top <= 2^47.
  Hypothesis SPW : ATOP + 8388608 <= usp.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis HID : forall z, SB <= z < SB + Z.of_nat (length (SBLK inp)) -> m (wa z) = wrap_mem inp mbase ph entry sp draw (wa z).

  Definition round_dn64 (x : Z) : Z := x / 64 * 64.
  Definition round_up64 (x : Z) : Z := (x + 63) / 64 * 64.

  Lemma sb_ge : usp + 24 <= SB.
  Proof.
    pose proof (str_base_ge _ _ _ _ _ _ G) as SG. pose proof (head_len_ge (kb_rseq (in_kernel inp)) argv envp) as HG.
    unfold argc, envc in HG. lia.
  Qed.

  Lemma arg_pack : forall i s, nth_error argv i = Some s ->
    exists off (slack : list byte) (r : region),
      nth_error (str_ptrs SB argv) i = Some (SB + off) /\ 0 <= off
      /\ bytes_at asegs m (SB + off) (s ++ Z_to_bv 8 0 :: slack)
      /\ (- (SB + off + Z.of_nat (length s) + 1)) mod 8 <= zlength slack
      /\ usp + 24 <= SB + off
      /\ shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r) /\ r_lo r < r_hi r
      /\ inreg r (SB + off) (Z.of_nat (length s) + 1 + zlength slack)
      /\ usp + -112 <= r_rlo r /\ ATOP <= r_rlo r /\ r_rhi r <= 2^47
      /\ SB + off + Z.of_nat (length s) + 1 + zlength slack <= 2^47.
  Proof.
    intros i s Hn.
    destruct (arg_string inp mbase ph entry sp draw m G IMGHI T8 HID i s Hn) as (off & Hp & Ho & slack & SL & FIT & BY).
    cbv zeta in SL, FIT.
    pose proof sb_ge as SG. atop_facts.
    assert (LS : 0 <= zlength slack) by (unfold zlength; lia).
    assert (HE : SB + off + Z.of_nat (length s) + 1 + zlength slack <= 2^47 - 8) by lia.
    assert (D1 : SB + off - 63 <= round_dn64 (SB + off) <= SB + off /\ round_dn64 (SB + off) mod 64 = 0) by (unfold round_dn64; Z.div_mod_to_equations; lia).
    assert (U1 : SB + off + Z.of_nat (length s) + 1 + zlength slack <= round_up64 (SB + off + Z.of_nat (length s) + 1 + zlength slack) <= 2^47
                 /\ round_up64 (SB + off + Z.of_nat (length s) + 1 + zlength slack) mod 64 = 0) by (unfold round_up64; Z.div_mod_to_equations; lia).
    exists off, slack, (mkRegion (SB + off) (SB + off + Z.of_nat (length s) + 1 + zlength slack)
                                 (round_dn64 (SB + off)) (round_up64 (SB + off + Z.of_nat (length s) + 1 + zlength slack))).
    cbn [r_lo r_hi r_rlo r_rhi]. unfold inreg. cbn [r_lo r_hi].
    repeat match goal with |- _ /\ _ => split end; try exact Hp; try exact BY; try lia.
    apply (stack_shclean_init V m HM HP HAT); unfold Shadow.KEND; lia.
  Qed.
End ArgPack.
End CANSEC5.
