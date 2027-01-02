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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem Mem Cells Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsBoth. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W.AS Require Import MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X2W Require Import BothMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg ABytes StdioFiles Stdio_kit Stdio_iface F_syscalls AExit F_module_dtor AHarness_iface ADriver_iface.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Uint63.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require HexScanFast RwZeroFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_handoff0 () := KReplay.lz_vm "##{<I47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u><6option!uA/5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4UnpW2AS:MainExport5mfact00C!t@~!t@18!t@$_ok!tA~W5BothW4BImg5bsegs!uV~W2AS=MainFactsBoth>both_mem_factsK!y#15Logic2ex01I!s@;0!y[<4list!sF4!s`%3and00C9!uax3Lib4Step8rw_cells!|_>Z!|:I1!xr~!xr&:StdioFiles:file!u1%!v}=bool!vb|4Spec5!t`$9so_active!t:~!t:&;stdout_initC56Stdlib6ZArith6BinInt1Z3add!x@@1!tw~c6Prelim7zlength!v2~!v2&6so_buf!t7~!t7&8so_first!yj~!yj-lbf_nl!#3_9q00!xn<4landC!#<5?;bv_unsignedK!#4O@2I!#44|5Cells4cell00K!t6~!t6-5!uf<3nat!#5D-!sE71!vLB1C!#>P:!yP$nC!#?9;!|=~!|=08to_bytes!yV<2leK!#6T@2!ytA7Z_to_bv!v&<repeatK!#;@;!#9Dz3X2!#9C%;AD_handoff0:aimg_chunk!#=w9q!xf?!v0$1C4!vl&!ua%4List7existsb!xc<4andb!#7n<le!sC=6of_natC!|C~!|C$:cells_size!#4974True!#Ha-!sB41!tr~!tr%8!tr%wf!t8~7InitMem:rw!|M%_b!uN~!uN%;!uN%!t=$I!yv'9micromega:ZM!s1';!y4%!tS$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#CD<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!v#E3!sIE7!#4d<pow!#=a~!#=a,1!t6~!t6/4!#7+<modulo!sF<>pow_pos_nonneg!#<a=!#IE<:pow!sf'!#M{~BothW=F_!uI$e_dtor5gdesc!xY=sub!ta~!ta'ADriver_iface6ASTAGE!tE~!tE8:!tE%_LEN!v,34Znat5Nat2Z3inj!yB=to_natC!#;p68eq_ind_r!t'9Z2Nat2id!ul~!ul8<!ul,_Z!#@p6=!#CP$_!#F;%!uQ+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#D;~!#D;%?!#_#&_image0!~:86!~:%!#=+5;Zify!u1&7rew_iff!#6k<max!sjB9and!|`%!sOB!ta$ff!sLB5mkrel!#4^8iff!z?$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!#40,!t~<app!so?@!#MK$_!#70$_eq!uS87iff_sym!#87=7inj!wt7!sI-9i!#>4C8max_spec!#['8or!#Mn3!#nA42!#l^~!#l^0:mimg_cover!#K$?2!#JbE8!sJF5!#E]D2!#I%H5!~j~6MStateC!#XB%_!#_@,C;!#Wl~!#Wl17CANSEC48rwz_fa!#c+{2AS;HexScanFast5scanP!t:~!t:-:byte_zeroIC6!t?,!t8?6imagesAAsanUbsanOriginalO!s84_seg!#U1%003C6!#9c'!#j_%6Cyclic5Int63<Uint63Axioms4of_Z".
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
Ltac mf V m HM f H := pose proof (mfact_find bsegs V m _ f HM ltac:(vm_compute; reflexivity)) as H; cbn [mfact_ok zv cellw] in H.
Ltac pf V HP f H := pose proof (ho_pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv] in H.

(* [comment removed for export] *)
Section CANSEC2. Context {rc : runConstT}.
Lemma aimg_chunk : forall V m (l : list mfact) A cs,
  Forall (mfact_ok bsegs V m) l ->
  existsb (fun f => match f with MImg lo' hi' => (lo' <=? A) && (A + Z.of_nat (cells_size cs) <=? hi') | _ => false end) l = true ->
  cells_wf cs -> rw_bytes_b bsegs A (cells_bytes cs) = true -> 0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  rw_cells bsegs m A cs.
Proof.
  intros V m l A cs HM HE WF HB HA HHI.
  pose proof (cells_bytes_length cs WF) as LEN.
  assert (R : forall i, A <= i < A + Z.of_nat (cells_size cs) -> m (wa i) = None).
  { eapply mimg_cover; [exact HM| exact HE]. }
  eapply rw_cells_recast; [apply (rw_cells_image0 bsegs m A (cells_bytes cs))| exact WF| cbn [cells_bytes cbytes]; rewrite app_nil_r; reflexivity| cbn; rewrite LEN, Nat.add_0_r; reflexivity].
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
Lemma stderr_wfile0_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> stderr_wfile0 m.
Proof.
  intros V m HM. exists (Z_to_bv 64 5), z64, 0, 0, (repeat (Z_to_bv 8 0) 80).
  split; [| split; [vm_compute; reflexivity| split; [left; reflexivity| lia]]].
  aimg V m HM 0xd59c8 (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x67d440 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) H. exact H.
Qed.

Lemma stdout_file_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> stdout_file m stdout_init.
Proof.
  ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#$@Mp%1p%2p'2g0000S10g000OS11pB100!s4$mS12g001PS13g001nS14Q!s%1g002SS15O1O1S16O1S17O1!s4%8O1S19O1S1:g0038Q12Q13Q17O1S1;O1S1<O!t<,3Zg004;S1=g005mg007`S1>f1f0O3g009MS1?!s0$;IS1@Q1:Q!s~$;cS1A!s4%Q1Ag00<=S1BQ1<O1S1CQ1CQ1A!s+$Cg00<]S1Dg00=8S1EQ1>f5g00>aS1F!uH/??S1GQ!s%&4!s+4!s;8!ux&H!us%!s$AS1Ig00?dS1Jf3g00A\S1KQ11g00B<S1Lg00ChS1MO1g00EVS1NQ!to-!tC'!s//!ts8!u9/HO1S1O!tiE!s$%S1P!t@14Q18!sE/QO2S1Rg00F3S1Sn010!s#$20100S1TQ!uE$Q1LQ1MO1Q1NQ1Pg00FQS1U!u^%H<S1V!sD$O2S1WO2Q!sm0!zP$X!sm3P!sK6YQ!vY'Ie!sM&!vI2!v124!v:44Q!v8,S1ZO!v5>[!t+-G!t/7!tG+!sm>!u93\!uP$Q!t%$5O1f2!uI+KP!uI0!t-%!z$&]!s,%^!sC$G!s%~!t?'_!uH=!s$E!uj01S1`f1O;O4Q!}D$M<S1a!uh%MVS1bg00N4S1cQ19f3O2!x@46!s~,S1d!yR$O3Q1DQ!~2&!z+%N^S1eg00O>S1fg00PfS1gg00RNS1hQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00RmS1iO1!s$~!s$fS1j!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1kf0O2g00SLS1lQ1fO1O3S1mO4Q1DQ1a!#mN$SlS1nQ1<g00TKS1oQ11Q!#i6,p!#nb%TkS1q!s?+1S1rO3!#ci$VVS1sQ1WQ1QO2!s}$K!#iN&g00W2S1tO3!s>$BQ11O!t++Q1l!s6$O3!#p7$O2S1uO2S1vO2O2O2i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3g00WRS1wQ19Q1FQ1]!uJ%xQ!#ps&!#pO'!s/-!#eB&4Q1IQ1JQ1xQ1TQ1XQ1YQ!#iG6!#fn+!u[$1Q1bQ1c!tA$xO2Q!#fD'S1y!t'0PQ!wQ%!ue&!uY'!uQ'!uI%Q!u3&SO2S1z!u-$!t}:3!t}FQ1z!t~1y!sf0!t`@g00X8S1{Q1<!tc$;!tc&|Q1jO3S1}!tk-!sz'2!tbLQ1}O;S1~!tf52!tf:Q!tY&|Q1kO3S20g00XWS21!s^&1!tJ-S!s%'[!tJ6^!tJ%22O4S23!tM3!#qR$eQ1fQ1gQ1kQ20O2Q!|],24O4S25!|`+Q!|[$Q1iQ20O3Q1q!{M+1S26O3S27!sR$sQ1U!yC$!sD&2!|M$S28!|P'tQ1tO3S29!|I0l!s-0!|I'S2:O2S2;O2S2<O2S2=!~V$Y2S2>f2f1Q1?Q1IQ22f0g00ZjS2?Q1Kg00[DS2@O2S2A!tE%g00[dS2BQ1=!s%'Kf0!t[%!s%+g00\@S2Cg00\^S2D!w1$O2Q2DQ1NQ1Ig00];S2Eg00][S2FQ22O!uY$S2Gf0O2O2!sq+i241fi251ai261wi271vi281ni291ci2:3lo'i2;3hi'n011240009301251261272!s1%8!s9=81292112:12;!sA'!s-3!yh$4Q1?O3Q2@O3dQ!{V$_GS2HQ1DQ!s+~!s+L1aQ10Q1j!|}%2IQ2HO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2!yn$RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_!yi$_cS2`Q21Q2HQ2_Q!s2,^!s2-]!s2-\!s2-[!s2-Z!s2-Y!s2-X!s2-W!s2-V!s2-U!s2-T!s2-S!s2-R!s2-Q!s2-P!s2-O!s2-N!s2-M!s2-L!s2-K!s2-J!s2'I!s5$?!wc%O2Q2`O4!s$Qg00`?S2a!|6$eQ!}B-aiS2bQ1>!|c%cWS2c!|[%!ze'1lg00eDS2dO1Q1BQ2dO1g00f0S2eQ11!s3%NS2f!s3+lS2gg00gPS2h!s;'h;S2ig00hZS2jQ2jg00i:S2kg00iZS2l!#z^$jES2mQ11!#8F$2ng00jhS2oQ!s<&IO2S2p!uE$kOS2qO7g00koQ!t6&Q2kO2S2rg00lQf0f2!u_/mCf0f2O2!uM%g00m!#?n$Sf1O3O4S2si2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>Q1sQ1S!tc$f0i2?7__arith!sD$?Q1lQ!vQ/Q!vL&Q!vG&Q2g!u,,iQ!v3$Q2kQ!v%'nNS2tQ11Q2p!ut'!$-C4!$#;/S2uO2O3Q2og00o1!sb$!s_/!$#o$2vO2Q19O3S2wO4Q2qO7Q2rQ2s!ul%!u`%!uW-NQ1IQ2u!}P$oTQ2v!su$8!#6j$xO2f0!uf'sQ2GQ2xO2eO;Q23f0i2@1H!sD$@Q21Q1yQ2=!{,$!xN%Q1yd!{E$5Q2<Q!#9<,PQ24f0!x&+Q!#8zAQ2CQ!#8p$P!#8p+PQ2EQ2FQ24!#8f&y!#8f1!#8:~!#8:5!#6[&kQ1kO3!~/-k!~/&Q2a!t|$!}T,Q!}O&PQ2c!u?%!}J,!yr]Q2nQ!|`,PO2S2z!xwGS!sS$!x],!tQ`!{@%z!tT'QO2S2{!zz$Q!zUIRQ!z;4y!z;,5!s?&!z6$27Q2;!w4$CQ26O2!s:$8Q2:!veh{!vZJQ!t|2EQ!#Lv%!#B{&O!u~%eQ28eQ29!u#$!#Bq0O2i2A2_H!yu$A!#8'+Q!#Dx-IQ!#F`0!#Df5p!#Df%rO3Q1u!#Fo$O2e!su'i2B2HM!t3$Bi2C1m!s1$Ci2D1V!s1$Do").
Qed.

(* [comment removed for export] *)
Lemma canary_seg_bytes : forall k, (k < 8)%nat ->      (* [comment removed for export] *)
  segment_byte_at (seg_bytes TgtO_zlib_uncompress_fuzzer_both_segment_003) (0x67cd78 - 0xd3000 + N.of_nat k)%N = Some (Z_to_bv 8 0).
Proof. intros k Hk. do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma canary_wr_at : forall m, wr_at bsegs m 0x67cd78 8.
Proof.
  intros m. split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
  destruct (m (wa (0x67cd78 + i))) as [b|] eqn:E; [discriminate|].
  rewrite wa_unsigned by lia. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 (0x67cd78 + i)); destruct (Z.leb_spec0 (0x67cd78 + i + 1) 0x3b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x3b000 (0x67cd78 + i)); destruct (Z.leb_spec0 (0x67cd78 + i + 1) 0xcd000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xcd000 (0x67cd78 + i)); destruct (Z.leb_spec0 (0x67cd78 + i + 1) 0xd3000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xd3000 (0x67cd78 + i)); destruct (Z.leb_spec0 (0x67cd78 + i + 1) 0x67f000); cbn [andb]; try lia.
  replace (seg_writable TgtO_zlib_uncompress_fuzzer_both_segment_003) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base TgtO_zlib_uncompress_fuzzer_both_segment_003)) with 0xd3000 by (vm_compute; reflexivity).
  replace (Z.to_N (0x67cd78 + i - 0xd3000)) with (0x67cd78 - 0xd3000 + N.of_nat (Z.to_nat i))%N by lia.
  rewrite canary_seg_bytes by lia. discriminate.
Qed.
Lemma ssp_guard_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> rw_cells bsegs m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
Proof.
  intros V m HM. mf V m HM (MRo (ZLit 6802808) 8 (ZV 45)) H. unfold ssp_guard.
  pose proof (cellw_bytes 8 (V 45%nat) eq_refl) as (Cb & Cs & Cwf). change (cellw 8 (V 45%nat)) with (C8 (Z_to_bv 64 (V 45%nat))) in Cb, Cs, Cwf.
  split.
  - split; [cbn; split; [exact Cwf| exact I]|]. cbn [cells_bytes]. rewrite app_nil_r, Cb. exact H.
  - cbn [cells_size]. rewrite Cs. apply canary_wr_at.
Qed.

Lemma errno_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> rw_cells bsegs m 0x65cc94 [C4 z64].
Proof. intros V m HM. aimg V m HM 0x65cc94 [C4 z64] H. exact H. Qed.
(* [comment removed for export] *)
Lemma run_rw_cells : forall m A n (b : byte),
  0 <= n -> (forall i, 0 <= i < n -> m (wa (A + i)) = Some b) -> wr_at bsegs m A n ->
  rw_cells bsegs m A [CB (Z.to_nat n) (repeat b (Z.to_nat n))].
Proof.
  intros m A n b Hn Hz (W1 & W2 & W3). split.
  - split; [cbn; split; [rewrite repeat_length; reflexivity| exact I]|].
    cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [rewrite repeat_length, Z2Nat.id by lia; lia|].
    intros i Hi. rewrite repeat_length in Hi. rewrite (nth_error_repeat b Hi).
    unfold mrd. rewrite (Hz (Z.of_nat i) ltac:(lia)). reflexivity.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. split; [lia|]. split; [lia|]. exact W3.
Qed.

Lemma rw_cells_join : forall m A n1 n2 (j1 j2 : list byte),
  rw_cells bsegs m A [CB n1 j1] -> rw_cells bsegs m (A + Z.of_nat n1) [CB n2 j2] ->
  rw_cells bsegs m A [CB (n1 + n2)%nat (j1 ++ j2)].
Proof.
  intros m A n1 n2 j1 j2 H1 H2.
  pose proof H1 as [[[L1 _] _] _]. pose proof H2 as [[[L2 _] _] _]. cbn in L1, L2.
  assert (H : rw_cells bsegs m A ([CB n1 j1] ++ [CB n2 j2])).
  { apply (proj2 (rw_cells_app bsegs m A [CB n1 j1] [CB n2 j2])). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_recast; [exact H| cbn; split; [rewrite app_length; lia| exact I]| cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity| cbn; lia].
Qed.

(* [comment removed for export] *)
Lemma rw_C1_CB : forall m A (b : byte), rw_cells bsegs m A [C1 b] -> rw_cells bsegs m A [CB 1 [b]].
Proof. intros m A b H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| reflexivity| reflexivity]. Qed.

Lemma bytes_eq_of_unsigned : forall (bs bs' : list byte), map bv_unsigned bs = map bv_unsigned bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH]; intros [|b' bs'] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hb Hbs. f_equal; [apply bv_eq; exact Hb| apply IH; exact Hbs].
Qed.

(* [comment removed for export] *)
Lemma rw_C8_C4 : forall m A (v lo hi : word),
  rw_cells bsegs m A [C8 v] -> cells_bytes [C4 lo; C4 hi] = cells_bytes [C8 v] -> rw_cells bsegs m A [C4 lo].
Proof.
  intros m A v lo hi H E.
  assert (H' : rw_cells bsegs m A ([C4 lo] ++ [C4 hi])).
  { eapply rw_cells_recast; [exact H| cbn; tauto| exact E| reflexivity]. }
  apply (proj1 (rw_cells_app bsegs m A _ _)) in H'. exact (proj1 H').
Qed.

Lemma wr_at_sub' : forall m a n a' n', wr_at bsegs m a n -> 0 <= a' -> a <= a' -> a' + n' <= a + n -> wr_at bsegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

End CANSEC3.
Ltac norm_addr := match goal with |- rw_cells _ _ ?A _ => let a := eval vm_compute in A in change A with a end.

(* [comment removed for export] *)
Section CANSEC4. Context {rc : runConstT}.
Lemma zchunk_pointwise : forall m A n, rw_cells bsegs m A [CB (Z.to_nat n) (zeros n)] -> 0x67f000 <= A ->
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
  | MZeroC a n' => match zlit_of a with Some a' => (0x67f000 <=? a') && ((a' <=? lo) && (lo + n <=? a' + n')) | None => false end
  | _ => false
  end.
Lemma mzero_cover : forall V m (l : list mfact) lo n,
  Forall (mfact_ok bsegs V m) l -> existsb (mzero_covb lo n) l = true ->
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
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.

  (* [comment removed for export] *)
  Let WSH : wr_at bsegs m 0x7fffa000 0xcde00.
  Proof. mf V m HM (MWr (ZLit 2147459072) 843264) H. exact H. Qed.
  (* [comment removed for export] *)
  Lemma sh_zero1 : forall i, 0 <= i < 9452 -> m (wa (2147459072 + i)) = Some (Z_to_bv 8 0).
  Proof. mf V m HM (MZero (ZLit 2147459072) 9452) H. exact H. Qed.
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma rwz_fast : forall A n, 0xd3000 <= A -> 0 <= n -> A + n <= 0x67f000 ->
    HexScanFast.scanP (HexScanFast.byte_zeroI TgtO_zlib_uncompress_fuzzer_both_seg_bytes_003) 64 (Uint63.of_Z (A - 0xd3000)) (Uint63.of_Z n) = true ->
    rw_bytes_b bsegs A (repeat (Z_to_bv 8 0) (Z.to_nat n)) = true.
  Proof.
    apply (RwZeroFast.rw_bytes_b_zero_fast bsegs TgtO_zlib_uncompress_fuzzer_both_segment_003 TgtO_zlib_uncompress_fuzzer_both_seg_bytes_003 0xd3000 0x67f000);
      [ reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity
      | intros z H1 H2; rewrite a_find_segment_1 by lia;
        repeat match goal with |- context [(?a <=? z) && (z + 1 <=? ?b)] =>
          first [ replace ((a <=? z) && (z + 1 <=? b)) with true by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia)
                | replace ((a <=? z) && (z + 1 <=? b)) with false by (symmetry; apply andb_false_iff; first [left; apply Z.leb_gt; lia | right; apply Z.leb_gt; lia]) ] end;
        reflexivity
      | lia ].
  Qed.
  Lemma img_zero_chunk : forall A n,
    existsb (fun f => match f with MImg lo' hi' => (lo' <=? A) && (A + n <=? hi') | _ => false end) both_mem_facts = true ->
    rw_bytes_b bsegs A (repeat (Z_to_bv 8 0) (Z.to_nat n)) = true -> 0 <= A -> 0 <= n -> A + n <= 2^64 ->
    rw_cells bsegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros A n HE HB HA Hn HHI.
    pose proof (rw_cells_image0 bsegs m A (repeat (Z_to_bv 8 0) (Z.to_nat n))) as K. rewrite repeat_length in K. apply K.
    - intros a Ha. rewrite <- (Z_to_bv_bv_unsigned a). apply (mimg_cover bsegs V m _ A (A + n) HM HE). rewrite Z2Nat.id in Ha by lia. lia.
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
  Proof. mf V m HM (MCell (ZLit 2147468556) 1 (ZLit 6)) K1. apply (shadow_bytes_of_rw_cells_C1 bsegs m 2147468556 6 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab5 : forall i, 0 <= i < 7 -> m (wa (2147469532 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469532 7 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab6 : shadow_bytes m 2147469539 2147469540 (fun _ => 6).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147469539) 1 (ZLit 6)) K1. apply (shadow_bytes_of_rw_cells_C1 bsegs m 2147469539 6 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab7 : forall i, 0 <= i < 7 -> m (wa (2147469544 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469544 7 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab8 : shadow_bytes m 2147469551 2147469552 (fun _ => 6).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147469551) 1 (ZLit 6)) K1. apply (shadow_bytes_of_rw_cells_C1 bsegs m 2147469551 6 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab9 : forall i, 0 <= i < 8 -> m (wa (2147469556 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469556 8 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab10 : forall i, 0 <= i < 8 -> m (wa (2147469568 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147469568 8 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab11 : shadow_bytes m 2147468524 2147468525 (fun _ => 4).      (* [comment removed for export] *)
  Proof. mf V m HM (MCell (ZLit 2147468524) 1 (ZLit 4)) K1. apply (shadow_bytes_of_rw_cells_C1 bsegs m 2147468524 4 K1). intros z Hz. apply ref_find_segment_none; lia. Qed.
  Lemma sh_tab12 : forall i, 0 <= i < 32768 -> m (wa (2148243520 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2148243520 32768 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero4 : forall i, 0 <= i < 2148243520 - 2148235320 -> m (wa (2148235320 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148235320 (2148243520 - 2148235320) HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero5 : forall i, 0 <= i < 2148301584 - 2148301448 -> m (wa (2148301448 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148301448 (2148301584 - 2148301448) HM ltac:(vm_compute; reflexivity)). Qed.

  (* [comment removed for export] *)
  Lemma zrun_chunk : forall base len A n,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= A -> 0 <= n -> A + n <= base + len -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xcde00 ->
    rw_cells bsegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros base len A n Hz H1 H2 H3 H4 H5. apply run_rw_cells; [lia| | eapply wr_at_sub'; [exact WSH| lia| lia| lia]].
    intros i Hi. replace (A + i) with (base + (A - base + i)) by lia. apply Hz. lia.
  Qed.
  Lemma fill_chunk : forall A n c,
    (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 c)) -> 0 <= n -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xcde00 ->
    rw_cells bsegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 c) (Z.to_nat n))].
  Proof. intros A n c Hf H2 H4 H5. apply run_rw_cells; [lia| exact Hf| eapply wr_at_sub'; [exact WSH| lia| lia| lia]]. Qed.

  (* [comment removed for export] *)
  Lemma astat_shg0 : exists j, rw_cells bsegs m 0x7fffc4ec [CB 4 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468524) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468525) 3 249) F1.
    eexists. change 4%nat with (1 + 3)%nat.
    eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 3 249 F1); lia.
  Qed.
  Lemma astat_shg1 : exists j, rw_cells bsegs m 0x7fffc508 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468556) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468557) 7 249) F1.
    eexists. change 12%nat with (4 + (1 + 7))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468552 4 2147468552 4 (mzero_cover V m _ 2147468552 4 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg2 : exists j, rw_cells bsegs m 0x7fffc514 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468566) 1 (ZLit 7)) K1.
    mf V m HM (MFill (ZLit 2147468567) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468564 2 2147468564 2 (mzero_cover V m _ 2147468564 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg3 : exists j, rw_cells bsegs m 0x7fffc51c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468575) 1 (ZLit 3)) K1.
    mf V m HM (MFill (ZLit 2147468576) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468572 3 2147468572 3 (mzero_cover V m _ 2147468572 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg4 : exists j, rw_cells bsegs m 0x7fffc524 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468582) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468583) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468580 2 2147468580 2 (mzero_cover V m _ 2147468580 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg5 : exists j, rw_cells bsegs m 0x7fffc52c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468591) 1 (ZLit 1)) K1.
    mf V m HM (MFill (ZLit 2147468592) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468588 3 2147468588 3 (mzero_cover V m _ 2147468588 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg6 : exists j, rw_cells bsegs m 0x7fffc534 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468598) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468599) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468596 2 2147468596 2 (mzero_cover V m _ 2147468596 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg7 : exists j, rw_cells bsegs m 0x7fffc53c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468606) 1 (ZLit 3)) K1.
    mf V m HM (MFill (ZLit 2147468607) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468604 2 2147468604 2 (mzero_cover V m _ 2147468604 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg8 : exists j, rw_cells bsegs m 0x7fffc544 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468615) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147468616) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468612 3 2147468612 3 (mzero_cover V m _ 2147468612 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg9 : exists j, rw_cells bsegs m 0x7fffc54c [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468624) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468625) 7 249) F1.
    eexists. change 12%nat with (4 + (1 + 7))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468620 4 2147468620 4 (mzero_cover V m _ 2147468620 4 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg10 : exists j, rw_cells bsegs m 0x7fffc558 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468635) 1 (ZLit 1)) K1.
    mf V m HM (MFill (ZLit 2147468636) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468632 3 2147468632 3 (mzero_cover V m _ 2147468632 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg11 : exists j, rw_cells bsegs m 0x7fffc560 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468643) 1 (ZLit 2)) K1.
    mf V m HM (MFill (ZLit 2147468644) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468640 3 2147468640 3 (mzero_cover V m _ 2147468640 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg12 : exists j, rw_cells bsegs m 0x7fffc568 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468652) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147468653) 7 249) F1.
    eexists. change 12%nat with (4 + (1 + 7))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468648 4 2147468648 4 (mzero_cover V m _ 2147468648 4 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg13 : exists j, rw_cells bsegs m 0x7fffc574 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468663) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468664) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468660 3 2147468660 3 (mzero_cover V m _ 2147468660 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg14 : exists j, rw_cells bsegs m 0x7fffc57c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468670) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468671) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468668 2 2147468668 2 (mzero_cover V m _ 2147468668 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg15 : exists j, rw_cells bsegs m 0x7fffc584 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468679) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147468680) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468676 3 2147468676 3 (mzero_cover V m _ 2147468676 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg16 : exists j, rw_cells bsegs m 0x7fffc58c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468686) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468687) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468684 2 2147468684 2 (mzero_cover V m _ 2147468684 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg17 : exists j, rw_cells bsegs m 0x7fffc594 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468695) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147468696) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468692 3 2147468692 3 (mzero_cover V m _ 2147468692 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg18 : exists j, rw_cells bsegs m 0x7fffc59c [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468702) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147468703) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468700 2 2147468700 2 (mzero_cover V m _ 2147468700 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg19 : exists j, rw_cells bsegs m 0x7fffc5a4 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147468710) 1 (ZLit 7)) K1.
    mf V m HM (MFill (ZLit 2147468711) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468708 2 2147468708 2 (mzero_cover V m _ 2147468708 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg20 : exists j, rw_cells bsegs m 0x7fffc90c [CB 320 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469836) 64 249) F1.
    eexists. change 320%nat with (256 + 64)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469580 256 2147469580 256 (mzero_cover V m _ 2147469580 256 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 64 249 F1); lia.
  Qed.
  Lemma astat_shg21 : exists j, rw_cells bsegs m 0x7fffca4c [CB 20 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469916) 4 249) F1.
    eexists. change 20%nat with (16 + 4)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469900 16 2147469900 16 (mzero_cover V m _ 2147469900 16 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg22 : exists j, rw_cells bsegs m 0x7fffc5b4 [CB 160 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147468852) 32 249) F1.
    eexists. change 160%nat with (128 + 32)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468724 128 2147468724 128 (mzero_cover V m _ 2147468724 128 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 32 249 F1); lia.
  Qed.
  Lemma astat_shg23 : exists j, rw_cells bsegs m 0x7fffc654 [CB 640 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469396) 128 249) F1.
    eexists. change 640%nat with (512 + 128)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147468884 512 2147468884 512 (mzero_cover V m _ 2147468884 512 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 128 249 F1); lia.
  Qed.
  Lemma astat_shg24 : exists j, rw_cells bsegs m 0x7fffc8dc [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469539) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469540) 4 249) F1.
    eexists. change 12%nat with (7 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469532 7 2147469532 7 (mzero_cover V m _ 2147469532 7 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg25 : exists j, rw_cells bsegs m 0x7fffc8e8 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469551) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469552) 4 249) F1.
    eexists. change 12%nat with (7 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469544 7 2147469544 7 (mzero_cover V m _ 2147469544 7 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg26 : exists j, rw_cells bsegs m 0x7fffc8f4 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469564) 4 249) F1.
    eexists. change 12%nat with (8 + 4)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469556 8 2147469556 8 (mzero_cover V m _ 2147469556 8 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg27 : exists j, rw_cells bsegs m 0x7fffc900 [CB 12 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2147469576) 4 249) F1.
    eexists. change 12%nat with (8 + 4)%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469568 8 2147469568 8 (mzero_cover V m _ 2147469568 8 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg28 : exists j, rw_cells bsegs m 0x7fffca68 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469931) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469932) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469928 3 2147469928 3 (mzero_cover V m _ 2147469928 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg29 : exists j, rw_cells bsegs m 0x7fffca70 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469938) 1 (ZLit 6)) K1.
    mf V m HM (MFill (ZLit 2147469939) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469936 2 2147469936 2 (mzero_cover V m _ 2147469936 2 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg30 : exists j, rw_cells bsegs m 0x7fffca78 [CB 8 j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MCell (ZLit 2147469947) 1 (ZLit 4)) K1.
    mf V m HM (MFill (ZLit 2147469948) 4 249) F1.
    eexists. change 8%nat with (3 + (1 + 4))%nat.
    eapply rw_cells_join; [apply (zrun_chunk 2147469944 3 2147469944 3 (mzero_cover V m _ 2147469944 3 HM ltac:(vm_compute; reflexivity))); lia|]. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shg31 : exists j, rw_cells bsegs m 0x800b9840 [CB (Z.to_nat 40960) j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2148276288) 8192 249) F1.
    eexists. replace (Z.to_nat 40960) with (Z.to_nat 32768 + Z.to_nat 8192)%nat by (rewrite <- Z2Nat.inj_add by lia; f_equal).
    eapply rw_cells_join; [apply (zrun_chunk 2148243520 32768 2148243520 32768 (mzero_cover V m _ 2148243520 32768 HM ltac:(vm_compute; reflexivity))); lia|]. rewrite Z2Nat.id by lia. norm_addr. apply (fill_chunk _ 8192 249 F1); lia.
  Qed.
  Lemma astat_shd : exists j, rw_cells bsegs m 0x80012b98 [CB 256 j].      (* [comment removed for export] *)
  Proof. mf V m HM (MFill (ZLit 2147560344) 256 249) F1. eexists. apply (fill_chunk _ 256 249 F1); lia. Qed.

  Lemma gdesc_init :
       gdesc m 0xd5cc0 0x22760 0x4 0x20 0x1d202 0x22780 (2^64 - 1)
    /\ gdesc m 0xd5d00 0x22840 0x26 0x60 0x19aaa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5d40 0x228a0 0x17 0x40 0x1fcd3 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5d80 0x228e0 0x1b 0x40 0x21dd6 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5dc0 0x22920 0x14 0x40 0x14bfa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5e00 0x22960 0x19 0x40 0x13a96 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5e40 0x229a0 0x14 0x40 0x1e2e8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5e80 0x229e0 0x13 0x40 0x1937f 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5ec0 0x22a20 0x1d 0x40 0x1b426 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5f00 0x22a60 0x24 0x60 0x114ed 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5f40 0x22ac0 0x19 0x40 0x16df9 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5f80 0x22b00 0x1a 0x40 0x20fd8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5fc0 0x22b40 0x25 0x60 0x114f4 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6000 0x22ba0 0x1c 0x40 0x1ad36 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6040 0x22be0 0x16 0x40 0x20fe0 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6080 0x22c20 0x1c 0x40 0x1f1f8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd60c0 0x22c60 0x16 0x40 0x1d207 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6100 0x22ca0 0x1e 0x40 0x1a532 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6140 0x22ce0 0x15 0x40 0x1c946 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6180 0x22d20 0x17 0x40 0x11d18 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd61c0 0x22da0 0x400 0x500 0x15ef5 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd6200 0x232a0 0x1000 0x1400 0x19386 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd6240 0x246e0 0x3e 0x60 0x11d20 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6280 0x24740 0x3e 0x60 0x1dc16 0x25300 (2^64 - 1)
    /\ gdesc m 0xd62c0 0x247a0 0x40 0x60 0x176c3 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6300 0x24800 0x40 0x60 0x15eff 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6340 0x24860 0x800 0xa00 0x15482 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6380 0x25260 0x80 0xa0 0x11d34 0x25300 (2^64 - 1)
    /\ gdesc m 0xd63c0 0x25340 0x1e 0x40 0x1d202 0x25400 (2^64 - 1)
    /\ gdesc m 0xd6400 0x25380 0x16 0x40 0x1fcd3 0x25400 (2^64 - 1)
    /\ gdesc m 0xd6440 0x253c0 0x1c 0x40 0x21dd6 0x25400 (2^64 - 1)
    /\ gdesc m 0xd6480 0x60c200 0x40000 0x50000 0x1c93f 0x22703 (2^64 - 1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#,ipp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g00XWS10g00<]S11g00=8S12g007`S13p,1mg00>aS14g001nS15Q!s%1g00??S16Q16!s:'6Q!s5,!s+0g002SS17O1O1S18O1S19O1S1:O1S1;O1!s$%S1<O1S1=!s6'!s$/S1>g00N^S1?g00O>S1@g0101S1Ag00WRS1Bg001PS1CQ!ty4Q!tH'DO1S1EO1S1FO1S1GO1S1HO1S1IQ14!s[4!uB/!u]2!sj$JO1S1K!tp,LO1S1M!u05NO2O1Q1?Q1@Q1AQ1BQ!t>&!t]$O!sD;!tl$P!sD;5!t_-!u-5!s//!u1%!ux&QO1S1RO1S1SO!w'6T!s1,UO2O1S1V!tK:!tE8L!sz7W!u96g00F3S1X!t2%Y!sD'Y!t;76!s%~!s%~!w0$ZO1S1[!u~%\!v;5!s$~!s$'2O1g00SLS1]Q1@O1O3O3O3S1^!s/%!s3%_O4S1`Q12Q!~Y+EVS1aQ1>!wI$!|<$bO2S1c!wh%g011YS1d!wm$C!{v&eg013AS1fQ1P!y=-!|o$gO1S1hO1S1iO2!y#%!t^'S1jO4S1kO2Q11!s%$!tU'!z&=!z,%=O1S1lO1S1m!un3S1n!zwI6!s54KO1S1oO1S1pO1S1qO1S1r!vx5S1s!}RA6!~?&tO1S1u!sY%v!sY>!s%+8O1S1w!t4'xO1S1y!|7%z!~h@!s+>6Q1wO1S1{!u>5!uF,|!tkG!sv+!t,/o!sg%}O1S1~O1S20!t+42!zI$Q1^O3S22!z9+23O4S24!xb/aQ1nQ!z+$25!t\'!z#%eQ1fQ1yQ!yZ626O4S27O2S28!y]J6Q!yM629!uwI!s+%rO1S2:!sk5;!vh;6!v\-!#78$2<O1S2=O1S2>O1S2?!xX$2@!sd7HO1S2A!sG%B!t,=!ts2!s8+!#4/9S2C!sy%DQ!w_/EO4S2F!w_129!w_&G!w_62A!w_8HO4S2IO2S2J!~>M6Q!~6$2K!t{5L!z`K!w_7M!w_>9O1S2NO1S2!#=%-!w/9!{l86!s24F!tP3!t\1P!w>%Q!w>0RO4S2S!w>2L!w>&TQ!vn%UO2S2V!{OL!vf7W!{OL!s/%qO1S2XO1S2Y!ss5Z!#3A?!{J%[O1S2\O1S2]!un%^!w%F!vl/6!w+32!#<A=S2_!tb$!vy/`O4S2a!vy2W!vy&b!vy&cO2S2d!#:%O!ts%!u[$eO1S2fO1S2g!t`5h!zyL!w%6i!w%;{O1S2j!vq%k!ztR5!s516Q!#:G$!s$9S2l!vq4mO4S2n!vq2h!vq&o!vq&pO2S2q!zlM!vY6r!zlL6Q!zd%s!sk5t!~6/!z<D!v=2!vX55Q1ZO1S2!vQ@v!vQ4wO4S2x!vQ2r!vQ&y!vQ&zO2S2{!#6/N!z4%|!tP5}!z4LsO1S2~!s\$3!#=X,S31!z:;uO1S32!#6,C!}y=!vl,!#@%'S33!u;3O1S34!vg335O4S36!vg2}!vg%37!vg%38O2S39!z:M!v_53:!#6$N!s2%pO1S3;O1S3<O1S3!#R13S3>!vq;SO1S3?!#9xO!tN2!s5'2N!tE3!tO/@!vn4AO4S3B!vn13:!vn&C!vn&DO2S3E!#HxQ2eO1S3FO1S3G!tX5H!z_K!vf7I!#9p?1tO1S3JO1S3KO1S3L!sT/z!zi:!vy-!{t%!t<,M!vS4NO4S3O!vS2H!vS&PQ26O4S3QO2S3R!zCL!vC7S!vCF!vF+<!sf3O1S3T!yj/k!}fC!su-1!}l:2=O1S3U!t:5!tB,V!vN4WO4S3X!vN2S!vN&Y!y{&ZO2S3[!#5TN!ys%!#>N3S3]!vVI!sn+!}k$^O1S3_!ss5`!z';:O1S3a!}kG!vv/!w#8!xj0S3b!tR3c!vq4dO4S3e!vq2]!vq&f!vq&gO2S3h!zAM!vi6i!zAK!vY7j!vY;6Q!}V%kO1S3l!}VD!t2+!#:?'S3m!v14nO4S3o!v12i!v1&p!}L&qO2S3r!#CpR!ua1!#cD$S3sO1S3tO1S3uO1S3vO1S3wO1S3x!v%5y!#5FH!u]%!zI$z!sk5{!#5N=RO1S3|O1S3}O2O1S3~!zTC!~:4!tL&!#A{3!tK$40!w7341O4S42!w72y!w7%43!zB%44O2S45!zBM!vZ546!vZI6Q!vR647!vR:3UO1S48!vJ$49!}xI!ts+!}W34:!v;4;O4S4<!v;146!v;&=!v;&>O2S4?!#5JOwO1S4@!u^5A!ywL!s%%}O1S4BO1S4C!ss5D!vS-!y_E!t'+!#9,4!s%%[O1S4E!t53!t=,F!v\4GO4S4H!v\2A!v\&I!v\&JO2S4K!yqL!vT7!#VWK!vD7!#VW-!yYB!v2+!#k3+4N!ul4OO4S4P!ul2!#U]%4Q!ul&RO2S4S!#BkQ3vO1S4TO1S4!#=R3S4V!#4KM!yJ%W!sk5X!|w:2uO1S4Y!|w%Z!#4CE!w<-!tJ215Q1!#[#3!tR/[!vq4\O4S4]!vq2V!vq&^!vq&_O2S4`!y_M!va6a!y_L!vY6b!#;n<2!|J$cO1S4dO2!#J>P!vX2!xw%!#LZ,S4e!tZ5f!va4gO4S4h!va2a!va&i!va&jO2S4k!#4xN!zL%l!tP5m!zLK!#h@54n!vC/@!#4hN!vR56Q1JO1S4o!t//p!t@3q!vO4rO4S4s!vO2m!vO&t!vO&uO2S4v!z2M!vG6w!}mN1~!sf3O1S4xO2!#M_>h!sL%yO1S4z!sQA!s%-!#`0&S4!#U5%S4|O1S4}!{L=1!w=26!s534c!u35!uH-S50!tmJ!t:55Q3!#dX%S5!s,&2!t;453!t-%^O3S54!xY+55O4S5!#W514w!xY%57!t^'!#jO,4}!#jO658O4S59O2S5:!#ErR6Q3uO1S5;O1S5<O1S5!#S845>!v9U!s;$!{b/!s|5?!w;@!yN$5@O1S5AO1S5B!sTA|O1S5CO1S5DO1S5E!sT>!}g2!u{%!#\/65!#?@$!wx/GO4S5!#?@15>!wx&I!wx65E!wx8JO4S5KO2S5L!}{L!w`7M!w`I6Q!zT7!$,<:4EO1S5OO2O1S5P!sG'z!t9H4pO1S5Q!t71R!~\L!u%/!s2%3kO1S5S!so%TO1S5UO1S5V!uE5W!|s-X!wy,YO4S5Z!wy2M!wy&[!#O?$5\O2S5]!#9wN!|;%^!tU5_!u_I!|8'5!s[$`!sn3O1S5!#Ut-!wNE6!}431!vm2!$155!t:,!#?'$!vV/cO4S5d!vV2_!vV&e!vV&fO2S5g!{%M!vN6h!#3cM!vF9!#oN-!#=C+!#`::6!v:7!s/-2>!t25!t:,j!vF4kO4S5l!vF2!#o6%5m!vF&nO2S5o!#HEQ!#7;$!|_$q!tX5r!|_O!s|-3!#x$,S5!#oZ45t!vmS!#<R$!#<?/u!vE4vO4S5w!vE2!#o&%5x!vE&yO2S5z!yeM!v56{!yeI6Q!uq7!$-N:!#9~$!#?i:!#9n$~!#9i@!tQ5!s/-!#@/4!td-60!vk361O4S6!#Y215{!vk%63!tS'!#9}-~!#9}664O4S65O2S66!#5ROpO1S67!tx58!wCK!s2%5T!ug99!vi;gO1S6:!#:U:{O1S6;!#9b@!#3P'!#:A06<!w&4=O4S6>!w&168!w&&?!w&66;!w&8@O4S6AO2S6B!{?L!vz7C!~NI6Q!#;b56!#Z1-!#SM5!$BQL!t6/!#9G;S6!#B^%^O3S6F!vr,GO4S6!#Au16C!vr&!#Z7%6JO2S6K!#FGR!#52$t!tO'LO1S6!$G@46N!u`L6Q5UO1S6O!sk5!$GI-!#ZY42DQ!uj/QO4S6R!uj2N!uj&S!uj&TO2S6U!y6M!uP6!x2J6Q!uH7!$GX-!#`A42Q!uH0XO4S6Y!uH2!#Xd%6Z!uH&[O2S6\!#3YK6!$I?66]!zVR!#=r7!#g:3!t87^!#3=@!s%-5A!sb3_!sbMD!sb3!#r~;6!s%45Q!#Yh56a!sgA!tQ2!yN6b!}a+!xP,cO4S6!#D&16!#r~%6e!t<'!#5R-`!#5R7fO4S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2Q10Q1`Q1kg00Y2S77p,1Vp!$KS$9MS78Q1>Q1_p,2HMg00Zjg00A\S79g00[DS7:O2S7;g00M<S7<Q!s>%dS7=g004;S7>Q!s%&9f0g00W2S7?Q!s%-g00\@S7@g00\^S7Af1Q1>O2Q7AQ1aQ1>g00];S7Bg00][S7CQ1!#u|$2S7Df0O2O2!sq+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120Q78O3Q7:O3dQ10g00_GS7EQ11Q!s+J7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2g00_cS7LQ10!sW$KQ!s2,J!s2-I!s2-H!s2-G!s2-F!s2-EQ7LQ7LO4S7MO4!s$/S7Ng00`?S7O!wN$eQ7;Q!xd'aiS7PQ13!w{%cWS7Q!ws%!u}+]g00eDS7RO1g00<=S7SQ!s3&f0S7Tg000OS7U!s8%NS7VQ!s3'lS7Wg00gPS7X!s;'h;S7Yg00hZS7ZQ7Zg00i:S7[g00iZS7\Q7Ug00jES7]Q7UQ1XO2S7^g00jhS7_Q!s<&>O2S7`O4g00kOS7aO7g00koQ!t6&Q7[O2S7bg00lQf0f2!ui/mCf0f!zA$:O3dg00mo!t8%f1O3O4S7ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00VVS7dQ1X!th$f0i2;7__arith!sI$;g013a!#6X&!$L;$7eQ2AO2S7fg014IS7gQ1XQ7eO2Q!sq%2AO2Q!s<$g00oTQ!sW+hO2pB1000!s+%S7i!sX&7eO2S7jQ7Eg014e!sX%f1O3pB0000i2<2Ha!{P$<S7kQ!sP$!sa'!s{/!sF$lQ1]!xW$Q!x_&Q7T!v{&!xP%Q7W!w6,YQ!x<$Q7[Q!x2'nNS7mQ7UQ7`!w}&!u5%nO3Q7_g00o1!sD$!sA$!un$1IO3S7oO4Q7aO7Q7bQ7c!wJ%!w>%!w5%!u$$aQ1>!v@&hO2f0!w,%i2=6__sat!s6%=i2>!s6%1!s6$>Q7dQ7D!sY$eO;Q1`f0i2?1H!sD$?Q!#6F+Q78Q1cQ1jp,2HM!yT+Q7=Q!#5s/Q!#5n0Q7@Q!#5d$c!#5d+cQ7BQ7CQ1j!#5Z&p!#5Z1!#5-~!#5-37MQ7O!t[$!~g,Q!~b&cQ7Q!tv%!~],!xr]Q7^Q7_Q!xs21bO2S7qO3S7r!xXGX!vk$!xP'Q7fQ7iQ7kQ!z_b!te'r!te'4!}O%2S7s!z_$Q!zGLc!sc,!zL0!zB%!z8-p!z8,k!sK&?O4Q10Q28Q76!s/$4Q27!zG3nQ23!zG[n!zG,n!zG&23!zG't!zG~!zGENQ7O!t[$!zG5nQ7Q!tv%!zGo!xW%nO2S7u!z9Jn!z9~uQ!#5b%!z%Mn!#5J4!y|4t!y|+24!y|'!yh225Q26!yhZ25!yh+25!yh'6!#:q$vO2S7w!#54~!#54H26O1eS7x!yn325!yn$6O1S7y!#5:uuQ!#5/$z!ytI25!yt~zQ!#4wR25!#4wJw!yy,7!#4w1JQ75!s/$FQ2I!z539Q2E!z5[9!z5,9!z5'E!#4w&{!#4w~!#4wIE!#4w529!z/$E!#4wv29O2S7|!z%J9!z%~|!#4wS29!#4wE{!y|,F!#4w:GQ2H!yh[G!yh,G!yh'H!#4w$}O2S7~!#4w~!#4wIHO1eS80!yn4G!yn$HO1S8!#C3v|!#4w$82!ytJG!yt}82!#4wTG!#4wJ~!yy,I!#4w1VQ7!s/%SQ2U!z53LQ2R!z5[L!z5,L!z5'R!#4w%83!#4w~!#4wIR!#4w6L!z/$R!#4wwLO2S84!z%JL!z%~4!#4wTL!#4wD83!y|,S!#4w:T!#4w]T!yh,TQ7}O2S85!y^~!y^D!#4^5TQ!#4Vv84!#4V%6!ySJT!yS~6!#4VTT!#4VI85!yX,U!#4V1dQ73!s/$aQ2c!yl3WQ2`!yl[W!yl,W!#4V&`!#4V&7!#4V~!#4VI`!#4V6WQ7Q!tv%!#4VtWO2S88!z%JW!z%~8!#4VTW!#4VE7!y|,a!#4V:b!#4V]b!yh,b!#4V%9!#4V~!#4VUb!#4Vx8!#4V%:!ySJb!yS~:!#4VTb!#4VJ9!yX,c!#4V1qQ72!s/$nQ2p!yl3hQ2m!yl[h!yl,h!#4V&m!#4V&;!#4V~!#4VIm!#4V6hQ7Q!tv%!#4VthO2S8<!z%Jh!z%~<!#4VTh!#4VE;!y|,n!#4V:o!#4V]o!yh,o!#4V%=!#4V~!#4VUo!#4Vx<!#4V%>!ySJo!yS~>!#4VTo!#4VJ=!yX,p!#4V1{Q71!s/$xQ2z!yl3rQ2w!yl[r!yl,r!#4V&w!#4V&?!#4V~!#4VIw!#4V6rQ7Q!tv%!#4VtrO2S8@!z%Jr!z%~@!#4VTr!#4VE?!y|,x!#4V:y!#4V]y!yh,y!#4V%A!#4V~!#4VUy!#4Vx@!#4V%B!ySJy!yS~B!#4VTy!#4VJA!yX,z!#4V039Q70!s/$6Q38!yl3}Q35!yl[}!yl,}!#4V%35!#4V&C!#4V~!#4VH35!#4V6}Q7Q!tv%!#4Vt!|h$D!z%J}!z%~D!#4VT}!#4VEC!y|+36!#4V937!#4V\37!yh+37!#4V%E!#4V~!#4VT37!#4VxD!#4V%F!ySI37!yS~F!#4VS37!#4VJE!yX,8!#4V1EQ6~!s/$BQ3D!yl3:Q3A!yl[:!yl,:!#4V&A!#4V&G!#4V~!#4VIA!#4V53:Q7Q!tv%!#4Vs3:O2S8H!z%J:!z%~H!#4VS3:!#4VEG!y|,B!#4V:C!#4V]C!yh,C!#4V%I!#4V~!#4VUC!#4VxH!#4V%J!ySJC!yS~J!#4VTC!#4VJI!yX,D!#4V1RQ6}!s/$OQ3Q!yl3HQ3N!yl[H!yl,H!#4V&N!#4V&K!#4V~!#4VIN!#4V6HQ7Q!tv%!#4VtHO2S8L!z%JH!z%~L!#4VTH!#4VEK!y|,O!#4V:P!$<0\3P!yh,PQ7vO2S8M!y^~!y^E!$;o33PQ!$;gv8L!#4V%N!ySJP!yS~N!#4VTP!#4VJM!yX,Q!#4V1[Q6|!s/$XQ3Z!yl3SQ3W!yl[S!yl,S!#4V&W!#4V&O!#4V~!#4VIW!#4V6SQ7Q!tv%!#4VtSO2S8P!z%JS!z%~P!#4VTS!#4VEO!y|,X!#4V:Y!#B-]Y!yh,Y!#B-%Q!#B-~!#B-UY!#B-xP!#4V%R!ySJY!yS~R!#4VTY!#4VJQ!yX,Z!#4V1hQ6{!s/$eQ3g!yl3]Q3d!yl[]!yl,]!#4V&d!#4V&S!#4V~!#4VId!#4V6]Q7Q!tv%!#4Vt]O2S8T!z%J]!z%~T!#4VT]!#4VES!y|,e!#4V:f!#4V]f!yh,f!#4V%U!#4V~!#4VUf!#4VxT!#4V%V!ySJf!yS~V!#4VTf!#4VJU!yX,g!#4V1rQ6z!s/$oQ3q!yl3iQ3n!yl[i!yl,i!#4V&n!#4V&W!#4V~!#4VIn!#4V6iQ7Q!tv%!#4VtiO2S8X!z%Ji!z%~X!#4VTi!#4VEW!y|,o!#4V:p!#O^]p!yh,p!#O^%Y!#O^~!#O^Up!#O^xX!#4V%Z!ySJp!yS~Z!#4VTp!#4VJY!yX,q!#4V045Q6y!s/$2Q44!yl3yQ41!yl[!$#++3y!#4V%41!#4V&[!#4V~!#4VH41!#4V6yQ7Q!tv%!#4VtyO2S8\!z%J!$#A~\!#4VTy!#4VE[!y|+42!#4V943!#B-\43!yh+43!#B-%]!#B-~!#B-T43!#B-x\!#4V%^!ySI43!yS~^!#4VS43!#4VJ]!yX,4!#4V1?Q6x!s/$<Q4>!yl36Q4;!yl[6!yl,6!#4V&;!#4V&_!#4V~!#4VI;!#4V546Q7Q!tv%!#4Vs46O2S8`!z%J6!z%~`!#4VS46!#4VE_!y|,<!#4V:=!#4V]=!yh,=!#4V%a!#4V~!#4VU=!#4Vx`!#4V%b!ySJ=!yS~b!#4VT=!#4VJa!yX,>!#4V1KQ6w!s/$HQ4J!yl3AQ4G!yl[A!yl,A!#4V&G!#4V&c!#4V~!#4VIG!#4V6AQ7Q!tv%!#4VtAO2S8d!z%JA!z%~d!#4VTA!#4VEc!y|,H!#4V:I!#4V]I!yh,I!#4V%e!#4V~!#4VUI!#4Vxd!#4V%f!ySJI!yS~f!#4VTI!#4VJe!yX,J!#4V1SQ6v!s/$PQ4R!yl3LQ4O!yl[!%#-+4!%#-&4O!#4V&g!#4V~!#4VIO!#4V6LQ7Q!tv%!#4VtLO2S8h!z%J!%#-~h!#4VT!%#-Fg!y|,P!#4V:Q!#4V]Q!yh,Q!#4V%i!#4V~!#4VUQ!#4Vxh!#4V%j!ySJQ!yS~j!#4VTQ!#4VJi!yX,R!#4V1`Q6u!s/$]Q4_!yl3VQ4\!yl[V!yl,V!#4V&\!#4V&k!#4V~!#4VI\!#4V6VQ7Q!tv%!#4VtVO2S8l!z%JV!z%~l!#4VTV!#4VEk!y|,]!#4V:^!#4V]^!yh,^!#4V%m!#4V~!#4VU^!#4Vxl!#4V%n!ySJ^!yS~n!#4VT^!#4VJm!yX,_!#4V1kQ6t!s/$hQ4j!yl3aQ4g!yl[a!yl,a!#4V&g!#4V&o!#4V~!#4VIg!#4V6aQ7Q!tv%!#4VtaO2S8p!z%Ja!z%~p!#4VTa!#4VEo!y|,h!#4V:i!#4V]!$#$+4i!#4V%q!#4V~!#4VUi!#4Vxp!#4V%!%khI4!#~k~r!#4VTi!#4VJq!yX,j!#4V1vQ6s!s/$sQ4u!yl3mQ4r!yl[m!yl,m!#4V&r!#4V&s!#4V~!#4VIr!#4V6mQ7Q!tv%!#4VtmO2S8t!z%Jm!z%~t!#4VTm!#4VEs!y|,s!#4V:t!#4V]t!yh,t!#4V%u!#4V~!#4VUt!#4Vxt!#4V%v!ySJt!yS~v!#4VTt!#4VJu!yX,u!#4V05:Q6r!s/$6Q59!yl3wQ5!%#-Z4w!yl,w!#4V%5!%#-'w!#4V~!#4VH5!%#-64wQ7Q!tv%!#4VtwO2S8x!z%Jw!z%~x!#4VTw!#4VE!%r5+5!%#-:57Q58!yhZ5!%#-+57!yh'8!yh'y!yh~!yhEM!yh$8!yh657!yh$8O!#4nvx!#4n%!%y#I5!%#F~!%y#T5!%#FKy!yp,9!#4n1LQ6q!s/$HQ5K!z+3>Q5!#xVZ5!&E#+5>!z+'!#xV'!%y#~!%y#I5!#xV65>!z+$!#xVw5>O2S8!%y#I5>!z%~!%y#T5>!#4nE!%y#+5!#xV:5IQ5J!yh[!#xV+5I!yh'J!yh'}!#4n~!#4nIJ!yh7I!yh$J!#4nw!%xv&~!ykJ!#xn~~!#4nT!#xnK}!yp,K!#4n1]Q6p!s/$ZQ5\!z+3MQ5Y!z+[M!z+,M!z+'!'c2$2S90!#4n~!#4nIY!z+7M!z+$Y!#4nwMO2S91!z%JM!z%}91!#4nTM!#4nD90!y|,Z!#4n:[!$V~\5[!yh,[!$V~$92!y^~!y^E!$V~35[!$V~w91!#4V$93!ySJ[!yS~3!#4VT[!#4VI92!yX,\!#4V1gQ6o!s/$dQ5f!yl3_Q5c!yl[_!yl,_!#4V&c!#4V&4!#4V~!#4VIc!#4V6_Q7Q!tv%!#4Vt_O2S95!z%J_!z%~5!#4VT_!#4VE4!y|,d!#4V:e!#4V]e!yh,e!#4V%6!#4V~!#4VUe!#4Vx5!#4V%7!ySJe!yS~7!#4VTe!#4VJ6!yX,f!#4V1oQ6n!s/$lQ5n!yl3hQ5k!yl[!%xv+5!%xv&5k!#4V&8!#4V~!#4VIk!#4V6hQ7Q!tv%!#4VthO2S99!z%Jh!z%~9!#4VT!%xvE98!y|,l!#4V:m!#4V]!#r$+5m!#4V%:!#4V~!#4VUm!#4Vx9!#4V%;!ySJ!#qk}9;!#4VTm!#4VJ:!yX,n!#4V1zQ6m!s/$wQ5y!yl3rQ5v!yl[!%xv+5!%xv&5v!#4V&<!#4V~!#4VIv!#4V6rQ7Q!tv%!#4VtrO2S9=!z%J!%xv}9=!#4VT!%xvE9<!y|,w!#4V:x!#4V]x!yh,x!#4V%>!#4V~!#4VUx!#4Vx=!#4V%?!ySJx!yS~?!#4VTx!#4VJ>!yX,y!#4V066Q6l!s/$2Q65!yl3{Q6!%#^Z5{!yl,{!#4V%61!#4V&@!#4V~!#4VH6!%#^65{Q7Q!tv%!#4Vt{O2S9A!z%J{!z%~A!#4VT{!#4VE@!y|+62!#4V963Q64!yhZ6!%#^+63!yh'4!yh'B!#j~~!#j~H64!yh663!yh$4!#j~v9A!#4n%C!ykI6!%#v}9C!#4nS6!%#vJ9B!yp,5!#4n1BQ6k!s/$>Q6A!z+38Q6=!z+[8!z+,8!z+'=!z+'D!#4n~!#4nI=!z+78!z+$=!#4nv68O2S9E!z%J8!z%~E!#4nS68!#4nE!'6x+6>!#4n:?Q6@!yh[?!yh,?!yh'@!yh'F!#4n~!#4nI@!yh7?!yh$@!#4nwE!#4n%G!ykJ?!yk~G!#4nT?!#4nJF!yp,A!#4n1KQ6j!s/$HQ6!%$626CQ6!$-^Z6!&$<+6C!z+'!$-^&9H!#4n~!#4nI!$-^66C!z+$!$-^w6CO2S9I!z%J!&$Q}9I!#4nTC!#4nEH!y|,!$-^:6!%$6]6!$-^+6!%$6%9J!y^~!y^D!$I~46!%$6x9I!#4V%K!ySJ!$-F}9K!#4VT!$-FJ9J!yX,!%$616UQ6i!s/$RQ6T!yl3NQ6Q!yl[N!yl,N!#4V&Q!#4V&L!#4V~!#4VIQ!#4V6NQ7Q!tv%!#4VtNO2S9M!z%JN!z%~M!#4VTN!#4VEL!y|,R!#4V:S!#4V]!&$8+6S!#4V%N!#4V~!#4VUS!#4VxM!#4V%O!ySJ!&#{}9O!#4VTS!#4VJN!yX,T!#4V1\Q6h!s/$YQ6[!yl3VQ6X!yl[!%$6+6!%$6&6X!#4V&P!#4V~!#4VIX!#4V6VQ7Q!tv%!#4VtVO2S9Q!z%J!%$6}9Q!#4VT!%$6E9P!y|,Y!#4V:Z!#4V]Z!yh,Z!#4V%R!#4V~!#4VUZ!#4VxQ!#4V%S!ySJZ!yS~S!#4VTZ!#4VJR!yX,[!#4V1dQ6!&-u26]Q6!$;mZ6!&-u+6!&-u&6!$;m'T!#4M~!#4MI!$;m66]Q7Q!tv%!#4Mt]O2S9U!yxJ!&-u}9U!#4MT!&-uE9T!ys,!$;m:6eQ6f!yh[!$;m+6e!yh'f!yh'V!#]E~!#]EIf!yh7e!yh$f!#]EwU!#4e%W!ykJ!$<,~W!#4eT!$<,KV!yp,!&/5,!s$aQ11g015IS9X!z\$1>Q1NQ1OQ1PQ1UQ1Wg017?Q7h!ts,S9YO8Q11Q!sY'nQ1sQ1vQ1yQ1|Q21Q!sG229Q2;Q2?Q2AQ2C!sG7LQ2MQ2O!sG$P!sG7WQ2ZQ2]!sG$_!sG7hQ2iQ2j!sG$l!sG7rQ2t!sh'v!sG7}Q31Q32Q2AQ34!sG63:Q3>Q3!u<$3@!sG7HQ3IQ3LQ1yQ3M!sG7SQ3T!ts&3V!sG7]Q3`Q3a!sG$c!sG7iQ3jQ3l!t1$m!sG7yQ3{Q3}Q2AQ40!sG646Q47Q48!sG$:!sG7AQ4D!sh'F!sG7LQ4M!sh'N!sG7VQ4XQ4Y!sG$[!sG7aQ4bQ4d!sG$f!sG7mQ4n!yG&4q!sG7wQ4xQ4zQ4}Q50Q53!sG35>Q5?Q5BQ5EQ5F!sG7MQ5NQ5OQ1yQ5RQ5W!sG4_Q5a!sG'b!sG7hQ5iQ2A!sG$j!sG7rQ5t!sG'u!sG7{Q5|Q5}Q5~Q60!sG668Q69Q6:Q6;Q6<!sG7CQ6D!w1&1UQ6E!sG4NQ6P!ws&2C!sG7VQ6W!x]&2P!sG+!sD']Q6^Q6_Q6`Q6aQ6b!sD$O2!s$_eo").
Qed.

  (* [comment removed for export] *)
  Lemma astat_cells :
       rw_cells bsegs m 0x65cc90 [C4 (Z_to_bv 64 (V 44%nat))]
    /\ rw_cells bsegs m 0x67cfa8 [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells bsegs m 0x67cfc8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
    /\ rw_cells bsegs m 0x16ba20 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0xd6510 [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells bsegs m 0xd30e0 [C8 dso])
    /\ rw_cells bsegs m 0x67d430 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xd5c90 [C8 (Z_to_bv 64 0xd5ba8)]
    /\ rw_cells bsegs m 0xd5ba8 stdin_cells
    /\ rw_cells bsegs m 0xd5ba0 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs m 0xd5ab0 [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells bsegs m 0xd7390 [C4 (Z_to_bv 64 1)]
    /\ rw_cells bsegs m 0xd64c0 [C8 (Z_to_bv 64 1)]
    /\ rw_cells bsegs m 0xd7430 [C8 (Z_to_bv 64 0)].
  Proof.
    repeat match goal with |- _ /\ _ => split end.
    - mf V m HM (MCell (ZLit 6671504) 4 (ZV 44)) H. exact H.
    - aimg V m HM 0x67cfa8 [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6803400) 1 (ZLit 1)) H. aimg V m HM 0x67cfc9 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
      exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
      apply (proj2 (rw_cells_app bsegs m 0x67cfc8 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
    - aimg V m HM 0x16ba20 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0xd6510 [C1 (Z_to_bv 8 0)] H. exact H.
    - exists (Z_to_bv 64 0xd30e0). aimg V m HM 0xd30e0 [C8 (Z_to_bv 64 0xd30e0)] H. exact H.
    - aimg V m HM 0x67d430 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0xd5c90 [C8 (Z_to_bv 64 0xd5ba8)] H. exact H.
    - unfold stdin_cells. aimg V m HM 0xd5ba8 [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 0xc3068); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 0xc3094); C8 z64; C8 (Z_to_bv 64 0xc31ac); C8 (Z_to_bv 64 0x67d850); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)] H. exact H.
    - aimg V m HM 0xd5ba0 [C8 (Z_to_bv 64 RSTDOUT)] H. exact H.
    - aimg V m HM 0xd5ab0 [C8 (Z_to_bv 64 RSTDERR)] H. exact H.
    - mf V m HM (MCell (ZLit 881552) 8 (ZLit 72340168526266369)) H. eapply (rw_C8_C4 _ _ _ _ (Z_to_bv 64 0x01010100)); [exact H| apply bytes_eq_of_unsigned; vm_compute; reflexivity].
    - mf V m HM (MCell (ZLit 877760) 8 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 881712) 8 (ZLit 0)) H. exact H.
  Qed.
End HandoffFacts.
Section HandoffFacts2.
  Variables (V : nat -> Z) (m : word -> option byte).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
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
    exists (repeat (Z_to_bv 8 0) (Z.to_nat 262144)). apply (img_zero_chunk V m HM 0x60c200 262144); [vm_compute; reflexivity| apply rwz_fast; [lia | lia | lia | vm_cast_no_check (eq_refl true)]| lia| lia| lia].
  Qed.

  (* [comment removed for export] *)
  Lemma rodata_sh0_init' : rodata_sh0 m.
  Proof.
    clear HAT. unfold rodata_sh0.
    replace (shad 0x10000) with 2147459072 by reflexivity. replace (shad 0x22740) with 2147468520 by reflexivity.
    split. { apply (sh_sub0 _ _ _ _ (sh_zero1 V m HM)); lia. }
    mf V m HM (MWr (ZLit 2147459072) 843264) W. eapply wr_at_sub'; [exact W| lia| lia| lia].
  Qed.

  (* [comment removed for export] *)
  Lemma rclean_stdout_buf_init : rclean m RBstdout.
  Proof.
    clear HAT. unfold RBstdout, rclean, shclean. cbn [r_lo r_hi r_rlo r_rhi].
    mf V m HM (MWr (ZLit 2147459072) 843264) W.
    replace (shad 0x67d440) with 2148301448 by reflexivity. replace (shad 0x67d880) with 2148301584 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148301449 2148301577 (fun _ => 0)); try reflexivity; try lia.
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
    mf V m HM (MWr (ZLit 2147459072) 843264) W.
    replace (shad 0x5fc1c0) with 2148235320 by reflexivity. replace (shad 0x60c200) with 2148243520 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148235320 2148243520 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero4 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma astg_init : ASTG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "##nDp%1p%2p%3p'2g00;Ig00<=S10g000mS11g001PS12g001nS13Q!s%$g002SS14O1O1O1S15O1S16O1S17O1S18Q18g00=8S19g007`S1:p,1mg017\S1;g00N^S1<g00O>S1=g00PfS1>g019SS1?f0O2g00SLS1@Q1=O1O3O4i202sjpB0120g00X8S1AQ17g00WRS1BQ16g00F3S1CO2S1DQ1?O3S1Eg01;NQ1?g01;mS1Fg00>aS1GQ!uB'!s%C5!u['H!s/%!s$3S1IO1S1Jg01<MS1Kg000OS1LQ1IQ1Lg00M<S1MQ1Lf0g00];S1NQ1JO1S1OO3i211z!uJ$1Q1KQ!s\'Q!sW$Q1If0O3!sE%g00ZjS1P!s>%O2S1QQ1Og01<kS1R!s]$@g00eDS1SO1Q10Q1SO1g00f0S1TQ1L!s3%NS1U!s3+lS1Vg00gPS1W!s;'h;S1Xg00hZS1YQ1Yg00i:S1Zg00iZS1[!uJ%jES1\!tY$!w4$]g00jhS1^Q!s<&!to$_O4g00kOS1`O7g00koQ!t6&Q1ZO2S1ag00lQf0f2Q1Pg00A\S1bg00[DS1cO2S1d!v#$bg00mCf0f2O2Q1cO3dg00mo!tM%f!y3$S1ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4g00VVS1fQ1C!t}$f0i257__arith!sI$5S1gO2O6Q1NQ1?O1g01=IO6O3Q1Mg0000S1hQ1?Q1JO3S1i!x-$hQ1J!s+$9Q!{Y%Q!z$1g00??S1j!s4$j!s%'!z02j!s%73Q!|}'!s$?S1k!s51lQ1<Q1=Q1>f0Q!|?$Q1Df0O3O2Q!|k061n!z#$6!u>1MQ1hf0!uZ$!sE'P!sE%!}Y$TK!sx$!s~&!v%&mO2S1ng01?F!s>0oO6!sw%Q1n!s9&pQ1pg01?hS1q!x>$0!ta$p-0i272cspB1127S1r!{x%!wK$@cS1s!sP-!sA$!s4%O1S1tg01AJp-0!s%%g01AhS1uO4S1vO4S1w!wc,O2Q1qQ11Q12Q1HO1S1xO1S1yg0038Q!#4z$zpB1!xZ${!tn$r!s5'|!tE${O1S1}Q1s!sC%!tt'Q1wO4S1~!t9%O1!t5$0g01BFS20O1Q1{Q1|!sq&21!u8&20!u8$22!sv${Q1|Q1}Q1~O4S23Q19g01CES24!sR'Q21!si'5!sY$!s=+Q22Q23O4S26g01D2S27Q25Q!s4%hS28!sR03Q28!t>'~!s2$!uB%w!s2$!w--vg01E_!s1$ug01FPO3O4!s$&3Q19O4Q1:g01GAS29!t1+1:O2O8!{s$29Q1{!w@%O8Q1l!s7$LQ1lO2!zf+!z8$mO2S2:!z`,!sD-n!sD&;!sD-24!sD$!ty%!s-'i281l!yW$8S2<i291a!s4$9S2=!vM$=Q2<!wA$!s[$s!sf3Q1tQ1tO4S2>O4S2?Q27Q2=Q2?!v5$!sc$2>!vA-!s^-g01GmS2@!zV,!vB'<!sI%2:Q2;!u,$hQ18Q1=i2:2b!{U%:S2A!s/$6S2B!tf$hQ2A!|H%!tw&!tN$1MQ18O1!u8'O4S2CO4S2D!tw$BQ2D!tk$!sc$2C!s2$!s^+!tR$!v]&!th&!w?%ng01H\!~Y+!}#$IG!tH&nQ1Jf0O6Q1mQ!x<&8!wT$O!wq+!s-+!xo%!s9/O2O:O;i2;5lemmapB012;f0g01J6!#6+'l!t&$yg00<]S2EQ1fQ1lg00N4S2FQ1xf0O2S2GO2g014IS2HQ2Gg00EVS2I!sd$NQ1n!t:$2!sJ$KiS2J!#3y&hQ!sx'Q!ss%2O2S2KO2S2LQ2HQ2KQ!sl'f0O1O2S2MO2O2!#5P$f0!v@$oO6!sm3!sP$NO2!sj$N!sj'OO2S2OO2O2Q2J!{M$OQ1L!sb33O2S2P!sb&P!sb%!u[%Q!tI+1f0Q1IQ1RQ1Ig01LES2RQ2EQ!u+,!t:$SO2!s<1I!vZ$1LlS2T!#;-&S2U!v;%S2Vg01MI!sV$S!s\2Q1Lf0i2<1x!tO$<!u/$TQ1Cf0!tb&<S2WQ1IO1S2XO1S2YO2S2Z!w:$N2!st$LQ1Pp-0Q2LO2Q1M!s1%Q2LO3eO3g01NXS2[!v6$!tI$1Lf0!t;&!s4$Q1Lg01O=Q2Hf1f0O2O1i2=1y!sJ$=!sP'KQ2KQ!#AL$2KO2Q2OQ2Zg01O!t$'!s%/2I!t4/!s19!sJ$!s%$P!tP%PA!t[+PdQ2I!t[&4O2i2>1m!s]$>!#;b&l!s%$!#C'$lO2Q1OQ2Yg01QHS2!|d%!t]+N!s%$!t]9h!sj'!zF&!s>'JQ2XQ2!#BA$!sr+F!sa0NQ2Wg01Qm!yH$IQ1QO<S2]O<OBO<O6f0O4Q2VQ2RQ1i!#E=&!#@n$Q2UO3S2^Q2[!t+'!#3y&N!#:w+hQ1hg01RZ!sc+f1!sI$!tx$3!sZ%!vB$3g01S7!vM&3!w}01?!tC+!u_'!s4$O2!uZ']O<S2_f5O4S2`Q2^g01SZS2a!s[&!#C=$!s['S2bg01T?!{J,cg01Ta!{t$H!s<'!u#&2UQ1IO3!|:%1f!vB$C!sD0CO3!|/%d!s5$LQ1gi2?2z0pB212?i2@2H!s2%@i2A4cstr!s4$AS2ei2B2E!sC%Bi2C3Ha!s3%CO2!#3>$!|v3!t}$f!#3+'yQ1BQ1xQ!~q$1y!td$zp,1mf0O1g01U;S2gQ17O1!vq&9g01U]!#6>$V!#M{$09MS2h!#EP&j!s+-!#DK02iQ!#LvAj!s54!#F+74!su%jO1S2!t10!s$?S2lp,2HMQ!#I\,[dg004;S2mQ!s%%1bf0g00W2S2nQ!s%-g00\@g00\^S2of1Q2iO2Q2oQ2l!z+$2!sO+i2D1fi2E1wi2F1vi2G1ci2H3lo'i2I3hi'n0112D00093012912E12F2!s1%6!s9=612G2112H12I!sA'!s-3!wg$DQ2hO3!#K~$Q2PQ!{5$Q!{0'2bQ2cQ!z$,LQ1@Q!#O$01WRQ1Lf!|'$!#Nz&1X0!#Mb+XQ1Y!s%$Zg01XTS2p!sB7Q1V!s=9!#6$$!#3[$lO2S2qQ1^g01Y!#D7$4O2S2rO4Q1`O7!skA2rg01Y[S2sg00nN!s9$qQ1_O3S2t!sh&O7Q2gQ1YO1Q!tv]!x]$1^Q!tfLQ2s!sa'lO2!tY+O8Q1aQ1e!#PB$!#P6$!#P,$i2J4__x1!x1$JQ!#=N,f0O2Q2Hf0Q!}m'!s?$2i!wh$2Hf1!t2%2!#Hj$pB112Jf0!#>,%8O2f5O!t9%5!#3V$!#3P$!#3H$!#3?$O:f3g01ZBf3O1O6i2K2Ha!sA$K!s+'0!s+'9g01\8!#3Q$!#7|%2^Q2_f1O4S2u!z&?!z#1Q!#U|%!y{'!yFH!#Y=I!#3?-jQ2jO!~~Hv!xS&q!xS+!wr9!wE$v!z{$f0!vxAQ!v0&!sl%BS2wQ!vB}2tQ!#X`+!vHP!s%1!#6RNx!{D+!vL@fQ2x!vLF!#7A+1^6g01_bg01a!#\F$RNS2yQ!s%~!s%~!s%%g00Rm!vsE!s$~1O1g01c4S2zg017?Q1lQ2vO2O1Q2zQ1IO1O4!#90$O6!zg~1]!|vL1C!|vI!#\3/fQ2Mg00oT!{m'!#>o%{!s6$HO1S2|O2S2}!#N%&!#d:0fQ2QQ!sC+1!v#@g013aQ2{Q2|!#Mj$1CQ2{O2!u2&!s</}!#7I,000!sH'{O2S2~g00_GS30g014e!sv%f!#BQ$!sW$012KQ2~Q3!s]+!st/12K!#3@eg00o1!#;:,!u<$xO3!~>J}!wl,i2L6__sat1!s6$Li2M!s6%!s_%M!x4=O!#Q'$Q2w!#d8$nQ1oO6O8O2i2N1H!sM$NQ1?f0O6i2O1E!s8$O!#d--;!#ZZ,?Q1E!#bW0eO4o").
Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1_init : atx_cells1 m.
  Proof.
    clear HAT. unfold atx_cells1, AATX, AATX_CALL, ACOV_HOOK.
    repeat match goal with |- context [(6802824 + ?b)%Z] => let v := eval vm_compute in (6802824 + b)%Z in change (6802824 + b)%Z with v end.
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - aimg V m HM 0x67cd88 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0x67cd8c [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6802832) 4 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 6802840) 8 (ZLit 6802848)) H. exact H.
    - aimg V m HM 0x67cda0 [C8 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6802856) 8 (ZLit 777296)) H. exact H.
    - mf V m HM (MCell (ZLit 6803112) 8 (ZLit 507656)) H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1w_init : atx_cells1w m.
  Proof.
    clear HAT. split; [exact atx_cells1_init|]. unfold AATX. split.
    - aimg V m HM 0x67cdb0 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0x67ceb0 [C8 (Z_to_bv 64 0)] H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma aincb_init : rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. unfold AAEF_INCB. aimg V m HM 0x60c1d4 [C1 (Z_to_bv 8 0)] H. exact H. Qed.
  Lemma alibc_init : exists cdt thr sec tm1, rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
  Proof.
    clear HAT. unfold ALIBC.
    mf V m HM (MCell (ZLit 6803400) 1 (ZLit 1)) H. aimg V m HM 0x67cfc9 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
    exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
    apply (proj2 (rw_cells_app bsegs m 0x67cfc8 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
  Qed.

  (* [comment removed for export] *)
  Lemma atrun_cells0_init' : rw_cells bsegs m 0x60c1d0 [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. aimg V m HM 0x60c1d0 [C1 (Z_to_bv 8 0)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma stage2_word_init : bytes_at bsegs m (usp + -8) (le8 z64).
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
    assert (W : wr_at bsegs m (shad ATOP) (17594333495296 - shad ATOP)).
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
  Hypothesis HAF : Forall (mfact_ok bsegs V m) (both_argv_facts r).
  Notation usp := (32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat)).

  Lemma argv_ptrs_init :
       bytes_at bsegs m (usp + 8) (word_to_le_bytes 8 (Z_to_bv 64
         (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat)))))
          + (472 + 32 * r))))
    /\ bytes_at bsegs m (usp + 16) (word_to_le_bytes 8 (Z_to_bv 64
         (Z.b2z ((1 mod two64) <? (V 1%nat mod two64))
          * (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 3%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat))))))
             + (473 + 32 * r))))).
  Proof.
    unfold both_argv_facts, argv0_z, argv1_z, usp_z in HAF.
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
  bytes_at bsegs m a bs -> (forall z, a <= z < a + Z.of_nat (length bs) -> m' (wa z) = m (wa z)) -> bytes_at bsegs m' a bs.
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

  Lemma SBLK_at : bytes_at bsegs m SB SBLK.
  Proof.
    eapply bytes_at_agree; [| exact HID].
    pose proof (init_stack_bytes bsegs inp mbase ph entry sp draw IMGHI) as B.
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
        /\ bytes_at bsegs m P (s ++ Z_to_bv 8 0 :: slack).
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
    pose proof (bytes_at_slice bsegs m SB SBLK (Z.to_nat off) (length s + 1 + Z.to_nat k) SBLK_at ltac:(lia)) as B.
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
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p.
  (* [comment removed for export] *)
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.

  (* [comment removed for export] *)
  Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof.
    clear A0I HP HAT. intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.

  Lemma vis_rng_gen : forall b n lo len,
    In (pagedown b, pageup (b + n)) (allow_of 2147450880 V both_vis) ->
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
  Lemma allow_in_app : forall k bn, nth_error both_vis k = Some bn ->      (* [comment removed for export] *)
    In (pagedown (zv V (fst bn)), pageup (zv V (fst bn) + zv V (snd bn))) (allow_of 2147450880 V both_vis)
    /\ In (pagedown (2147450880 + zv V (fst bn) / 8), pageup (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8)) (allow_of 2147450880 V both_vis).
  Proof.
    clear A0I HP HAT. intros k bn Hk. unfold allow_of. split; apply in_flat_map; exists bn; split; try (eapply nth_error_In; exact Hk); cbn; tauto.
  Qed.

  Lemma vis_rng : forall k bn lo len, nth_error both_vis k = Some bn ->
    zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2^64 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros k bn lo len Hk H1 H2 H3 H4. eapply vis_rng_gen; [exact (proj1 (allow_in_app k bn Hk))| lia| lia| lia| lia]. Qed.

  Lemma vis_rng_sh : forall k bn lo len, nth_error both_vis k = Some bn ->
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
  Lemma rng_image : forall lo len, 0x10000 <= lo -> lo + len <= 0x67f000 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros lo len H1 H2. eapply (vis_rng 11); [reflexivity| cbn; lia| cbn; lia| lia| lia]. Qed.
  Lemma rng_image_sh : forall lo len, 0x7fffa000 <= lo -> lo + len <= 0x800c7e00 -> rng (fp_ok lz AL) lo len.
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
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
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
      /\ bytes_at bsegs m (SB + off) (s ++ Z_to_bv 8 0 :: slack)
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
