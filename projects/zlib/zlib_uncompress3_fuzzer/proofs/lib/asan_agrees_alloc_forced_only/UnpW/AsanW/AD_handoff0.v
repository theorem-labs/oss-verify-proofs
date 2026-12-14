(* reloc-zl14c 30d6f39795a368b518f7e83932254b6c *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem Mem Cells Frame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AS Require Import MainExport MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW Require Import AsanMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.UnpW.AsanW Require Import AImg ABytes StdioFiles Stdio_kit Stdio_iface F_syscalls AExit F_module_dtor AHarness_iface ADriver_iface.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Uint63.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require HexScanFast RwZeroFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_handoff0 () := KReplay.lz_vm "#$RMI47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u><6option!uA/5Lists7ListDef6Forall00I:9OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libMasan_agrees_alloc_forced_only4UnpW2AS:MainExport5mfact00C!t;~!t;+8!t;$_ok!t<z5AsanW4AImg5asegs!uL}=MainFactsAsan>!sZ$mem_factsK!xk15Logic2ex01I!s@;0!yG<4list!sF4!s`%3and00C9!u\s3Lib4Step8rw_cells!|F>Z!{yI1!xc~nW:StdioFiles:file!u+%!vs=bool!vXw4Spec5!t[$9so_active!t5~io;stdout_initC56Stdlib6ZArith6BinInt1Z3add!x1@1!trz6Prelim7zlength!v$~io6so_buf!t2~io8so_first!yQ~!yQ%lbf_nl!#379q00!xZ<4landC!#;Q?;bv_unsignedK!#4#@2I!#3dw5Cells4cell00K!t1~!t1%5!u\<3nat!#4o-!sE71!vBB1C!#=b:!yA$nC!#>K;!{|~!{|'8to_bytes!yG<2leK!#6#@2!yeA7Z_to_bv!u}<repeatK!#:a;!#8j~nW;AD_handoff0:aimg_chunk!#=<9q!x]?!v+$1C4!vh&!u]%4List7existsb!xZ<4andb!#7G<le!sC=6of_natC!|5~:cells_size!#3y74True!#Ge-!sB41!tm~s8!tm%wf!t3y7InitMem:rw!|:%_b!uD~s;!uD%!t8$I!yb'9micromega:ZM!s1';!xx%!tN$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#BW<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!v#E3!sIE7!#4P<pow!#=?~!#=?$1!t1~!t1&4!#6f<modulo!sF<>pow_pos_nonneg!#<?=!#HX<:pow!sf'!#;;~=F_!uD$e_dtor5gdesc!xJ=sub!t\~nW=ADriver_iface6ASTAGE!t@~!t@3:!t@%_LEN!u{34Znat5Nat2Z3inj!y3=to_natC!#;H68eq_ind_r!t'9Z2Nat2id!ug~!ug3<!ug,_Z!#@>6=!#Br$_!#EX%!uL+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#Ck~em?!#]j&_image0!~086!~0%!#<a5;Zify!u+&7rew_iff!#6W<max!sjB9and!|[%!sOB!ta$ff!sLB5mkrel!#4T8iff!z:$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!#4',!t~<app!so?@!#Ll$_!#6~$_eq!uS87iff_sym!#8,=7inj!wt7!sI-9i!#=sC8max_spec!#Z98or!#M<3!#lk42!#k5~!#k5':mimg_cover!#JX?2!#J:E8!sJF5!#E5D2!#HYH5!~`y6MStateC!#WU%_!#^D,C;!#W#~!#W#,7CANSEC48rwz_fa!#b#v2AS;HexScanFast5scanP!t5~!t5%:byte_zeroIC6!t:,!t3@6images<AsanOriginalJ!s3/_seg!#T@%003C6!#9='!#i8%6Cyclic5Int63<Uint63Axioms4of_Z!y]y8RunConst4ATO!vwv4LibA6Shadow4KEND!#^\~!#^\/=ho_pfact_find!#v<~!#v<-?!sZ$pure!#v=%!#{?~!#{?'!u^$01I!t;~!t;30!x7~!x71<!x7+eqb!#}r~!#}r+p!#}r~!#:y4!zd+!yD~!yD-!$%]$9!t;~!t;,4zexp03!t:~!t:34!t:~!t:31!t:~!t:32!#{:?3!zi~!zi,9m!}>'!zh~!zh48!#sZy9AsanEmbed6ASHOFF!#Li<div!#<nx3Mem5wr_at!#s=~!#s=0!t=$_sub'!#OR=ul!sC<7div_mod!#L&73no!#ag<=mod_pos_bound!sMAneg!sM25!#Mb$PreOmega1Z;div_0_r_ext!sL>mod!sL+!x3t6Common7RunDraw:atop_range!#J=5!#ot:3!#JiC5Psatz06!sOK2!tLN2!s{K5!sOK7!sOK4!#M}=3Pol!#oV7!u>;1!#P$?3!#O\E!sJG7!#O]H!#r&E!#PrE4!#TG75False!$7Y{!#5n+4shad!#J3~ow8shad_!#6^~m2wa!#WlC1!u\~dow:unpoisone!#jW~nW9Stdio_kit6hull64!uM~dow7app_blk!t4~dowB!v[,_of_zeroC<!#;s~!#;s,!#X1&=H!s7%Facts27sh_sub0!#g2D;!#j>&it!#g`EBPreOrder!#hh,!#;k:;le_preord!#|<79SatDivModCZ_mod!#aA%!s,&!#5>E6!zg~!zg/7shclean".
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
  aimg V m HM 0xd47a0 (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x67c240 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) H. exact H.
Qed.

Lemma stdout_file_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> stdout_file m stdout_init.
Proof.
  ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#$@Wp%1p%2p'2g0000S10g000OS11pB100!s4$mS12g001PS13g001nS14Q!s%1g002SS15O1O1S16O1S17O1!s4%8O1S19O1S1:g0038Q12Q13Q17O1S1;O1S1<O!t<,3Zg004;S1=g005hg007VS1>f1f0O3g009>S1?!s0$;5S1@Q1:Q!s~$;OS1A!s4%Q1Ag00;iS1BQ1<O1S1CQ1CQ1A!s+$Cg00<IS1Dg00<dS1EQ1>f5g00>HS1F!uK2>fS1G!s7'G!sC-!s;2!s++!ux&H!us%!s$AS1Ig00?KS1Jf3g00A>S1KQ11g00A^S1Lg00CES1MO1g00DnS1NQ!to0G!s/=!s5+!s%/4Q1HO1S1O!tiE!s$%S1P!t@14Q18!sE/QO2S1Rg00EKS1Sn010!s#$20100S1TQ!uE$Q1LQ1MO1Q1NQ1Pg00EiS1U!u^%GOS1V!sD$O2S1WO2Q!sm0!zP$X!sm3P!sK6YQ!vY'I3!sM&F!u}1!wl/!s85!sP%!v8$S1ZO!v5B[!wO:!w:5!sA%!swB!uC3\!uZ$Q!t3$5O1f2!uS+JY!uS0!t+%!z2&]!s,%^!sC$G!s%~!t?'_!uJ?!s$C!uj01S1`f1O;O4Q!}N$L@S1a!uh%LZS1bg00M8S1cQ19f3O2!wD46!s~,S1d!y\$O3Q1DQ!~<&!z6%MbS1eg00NBS1fg00OeS1gg00QHS1hQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00QgS1iO1!s$~!s$fS1j!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1kf0O2g00RFS1lQ1fO1O3S1mO4Q1DQ1a!#mX$RfS1nQ1<g00SES1oQ11Q!#i@,p!#nl%SeS1q!s?+1S1rO3!#ci$UKS1sQ1WQ1QO2!s}$K!#iX&g00UgS1tO3!s>$BQ11O!t++Q1l!s6$O3!#pA$O2S1uO2S1vO2O2O2i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3g00VGS1wQ19Q1FQ1]!uJ%xQ!#p}&!#pY'!s/-!#eB&4Q1IQ1JQ1xQ1TQ1XQ1YQ!#iG6!#fn+!u[$1Q1bQ1c!tA$xO2Q!#fD'S1y!t'0PQ!wQ%!ue&!uY'!uQ'!uI%Q!u3&SO2S1z!u-$!t}:3!t}FQ1z!t~1y!sf0!t`@g00VmS1{Q1<!tc$;!tc&|Q1jO3S1}!tk-!sz'2!tbLQ1}O;S1~!tf52!tf:Q!tY&|Q1kO3S20g00WLS21!s^&1!tJ-S!s%'[!tJ6^!tJ%22O4S23!tM3!#q\$eQ1fQ1gQ1kQ20O2Q!|],24O4S25!|`+Q!|[$Q1iQ20O3Q1q!{M+1S26O3S27!sR$sQ1U!yC$!sD&2!|M$S28!|P'tQ1tO3S29!|I0l!s-0!|I'S2:O2S2;O2S2<O2S2=!~V$WgS2>f2f1Q1?Q1IQ22f0g00Y[S2?Q1Kg00Z5S2@O2S2A!tE%g00ZUS2BQ1=!s%'Kf0!t[%!s%+g00[1S2Cg00[OS2D!w1$O2Q2DQ1NQ1Ig00[lS2Eg00\LS2FQ22O!uY$S2Gf0O2O2!sq+i241fi251ai261wi271vi281ni291ci2:3lo'i2;3hi'n011240009301251261272!s1%8!s9=81292112:12;!sA'!s-3!yh$4Q1?O3Q2@O3dQ!{V$^3S2HQ1DQ!s+~!s+L1aQ10Q1j!|}%2IQ2HO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2!yn$RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_!yi$^OS2`Q21Q2HQ2_Q!s2,^!s2-]!s2-\!s2-[!s2-Z!s2-Y!s2-X!s2-W!s2-V!s2-U!s2-T!s2-S!s2-R!s2-Q!s2-P!s2-O!s2-N!s2-M!s2-L!s2-K!s2-J!s2'I!s5$?!wc%O2Q2`O4!s$Qg00^kS2a!|6$eQ!}B-`PS2bQ1>!|c%b9S2c!|[%!ze'1lg00caS2dO1Q1BQ2dO1g00dMS2eQ11!s3%kS2f!s3'eIS2gg00emS2h!s;'fXS2ig00g7S2jQ2jg00gWS2kg00h7S2l!#z^$hbS2mQ11!#8F$2ng00iES2oQ!s<&IO2S2p!uE$ilS2qO7g00jLQ!t6&Q2kO2S2rg00jnf0f2!u_/k`f0f2O2!uM%g00lL!t8%f1O3O4S2si2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>Q1sQ1S!tc$f0i2?7__arith!sD$?Q1lQ!vQ/Q!vL&Q!vG&Q2g!u,,iQ!v3$Q2kQ!v%'lkS2tQ11Q2p!ut'!$%|4!$#;/S2uO2O3Q2og00mN!sb$!s_/!$#o$2vO2Q19O3S2wO4Q2qO7Q2rQ2s!ul%!u`%!uW-NQ1IQ2u!}P$n1Q2v!su$8!#6j$xO2f0!uf'sQ2GQ2xO2eO;Q23f0i2@1H!sD$@Q21Q1yQ2=!{,$!xN%Q1yd!{E$5Q2<Q!#9<,PQ24f0!x&+Q!#8zAQ2CQ!#8p$P!#8p+PQ2EQ2FQ24!#8f&y!#8f1!#8:~!#8:5!#6[&kQ1kO3!~/-k!~/&Q2a!t|$!}T,Q!}O&PQ2c!u?%!}J,!yr]Q2nQ!|`,PO2S2z!xwGS!sS$!x],!tQ`!{@%z!tT'QO2S2{!zz$Q!zUIRQ!z;4y!z;,5!s?&!z6$27Q2;!w4$CQ26O2!s:$8Q2:!veh{!vZJQ!t|2EQ!#Lv%!#B{&O!u~%eQ28eQ29!u#$!#Bq0O2i2A2_H!yu$A!#8'+Q!#Dx-IQ!#F`0!#Df5p!#Df%rO3Q1u!#Fo$O2e!su'i2B2HM!t3$Bi2C1m!s1$Ci2D1V!s1$Do").
Qed.

(* [comment removed for export] *)
Lemma canary_seg_bytes : forall k, (k < 8)%nat ->      (* [comment removed for export] *)
  segment_byte_at (seg_bytes TgtO_zlib_uncompress3_fuzzer_asan_segment_003) (0x67bb78 - 0xd1000 + N.of_nat k)%N = Some (Z_to_bv 8 0).
Proof. intros k Hk. do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma canary_wr_at : forall m, wr_at asegs m 0x67bb78 8.
Proof.
  intros m. split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
  destruct (m (wa (0x67bb78 + i))) as [b|] eqn:E; [discriminate|].
  rewrite wa_unsigned by lia. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 (0x67bb78 + i)); destruct (Z.leb_spec0 (0x67bb78 + i + 1) 0x3b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x3b000 (0x67bb78 + i)); destruct (Z.leb_spec0 (0x67bb78 + i + 1) 0xcc000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xcc000 (0x67bb78 + i)); destruct (Z.leb_spec0 (0x67bb78 + i + 1) 0xd1000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xd1000 (0x67bb78 + i)); destruct (Z.leb_spec0 (0x67bb78 + i + 1) 0x67e000); cbn [andb]; try lia.
  replace (seg_writable TgtO_zlib_uncompress3_fuzzer_asan_segment_003) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base TgtO_zlib_uncompress3_fuzzer_asan_segment_003)) with 0xd1000 by (vm_compute; reflexivity).
  replace (Z.to_N (0x67bb78 + i - 0xd1000)) with (0x67bb78 - 0xd1000 + N.of_nat (Z.to_nat i))%N by lia.
  rewrite canary_seg_bytes by lia. discriminate.
Qed.
Lemma ssp_guard_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> rw_cells asegs m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
Proof.
  intros V m HM. mf V m HM (MRo (ZLit 6798200) 8 (ZV 45)) H. unfold ssp_guard.
  pose proof (cellw_bytes 8 (V 45%nat) eq_refl) as (Cb & Cs & Cwf). change (cellw 8 (V 45%nat)) with (C8 (Z_to_bv 64 (V 45%nat))) in Cb, Cs, Cwf.
  split.
  - split; [cbn; split; [exact Cwf| exact I]|]. cbn [cells_bytes]. rewrite app_nil_r, Cb. exact H.
  - cbn [cells_size]. rewrite Cs. apply canary_wr_at.
Qed.

Lemma errno_init : forall V m, Forall (mfact_ok asegs V m) asan_mem_facts -> rw_cells asegs m 0x65ba94 [C4 z64].
Proof. intros V m HM. aimg V m HM 0x65ba94 [C4 z64] H. exact H. Qed.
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
    HexScanFast.scanP (HexScanFast.byte_zeroI TgtO_zlib_uncompress3_fuzzer_asan_seg_bytes_003) 64 (Uint63.of_Z (A - 0xd1000)) (Uint63.of_Z n) = true ->
    rw_bytes_b asegs A (repeat (Z_to_bv 8 0) (Z.to_nat n)) = true.
  Proof.
    apply (RwZeroFast.rw_bytes_b_zero_fast asegs TgtO_zlib_uncompress3_fuzzer_asan_segment_003 TgtO_zlib_uncompress3_fuzzer_asan_seg_bytes_003 0xd1000 0x67e000);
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
  Lemma sh_tab12 : forall i, 0 <= i < 32768 -> m (wa (2148242944 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2148242944 32768 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero4 : forall i, 0 <= i < 2148242944 - 2148234744 -> m (wa (2148234744 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148234744 (2148242944 - 2148234744) HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero5 : forall i, 0 <= i < 2148301008 - 2148300872 -> m (wa (2148300872 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148300872 (2148301008 - 2148300872) HM ltac:(vm_compute; reflexivity)). Qed.

  (* [comment removed for export] *)
  Lemma zrun_chunk : forall base len A n,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= A -> 0 <= n -> A + n <= base + len -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xc9a24 ->
    rw_cells asegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros base len A n Hz H1 H2 H3 H4 H5. apply run_rw_cells; [lia| | eapply wr_at_sub'; [exact WSH| lia| lia| lia]].
    intros i Hi. replace (A + i) with (base + (A - base + i)) by lia. apply Hz. lia.
  Qed.
  Lemma fill_chunk : forall A n c,
    (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 c)) -> 0 <= n -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xc9a24 ->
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
  Lemma astat_shg31 : exists j, rw_cells asegs m 0x800b9600 [CB (Z.to_nat 40960) j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2148275712) 8192 249) F1.
    eexists. replace (Z.to_nat 40960) with (Z.to_nat 32768 + Z.to_nat 8192)%nat by (rewrite <- Z2Nat.inj_add by lia; f_equal).
    eapply rw_cells_join; [apply (zrun_chunk 2148242944 32768 2148242944 32768 (mzero_cover V m _ 2148242944 32768 HM ltac:(vm_compute; reflexivity))); lia|]. rewrite Z2Nat.id by lia. norm_addr. apply (fill_chunk _ 8192 249 F1); lia.
  Qed.
  Lemma astat_shd : exists j, rw_cells asegs m 0x80012954 [CB 256 j].      (* [comment removed for export] *)
  Proof. mf V m HM (MFill (ZLit 2147559764) 256 249) F1. eexists. apply (fill_chunk _ 256 249 F1); lia. Qed.

  Lemma gdesc_init :
       gdesc m 0xd4aa0 0x22760 0x4 0x20 0x1d1e7 0x22780 (2^64 - 1)
    /\ gdesc m 0xd4ae0 0x22840 0x26 0x60 0x19a8f 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4b20 0x228a0 0x17 0x40 0x1fce7 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4b60 0x228e0 0x1b 0x40 0x21dea 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4ba0 0x22920 0x14 0x40 0x14bfa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4be0 0x22960 0x19 0x40 0x13a96 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4c20 0x229a0 0x14 0x40 0x1e2fc 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4c60 0x229e0 0x13 0x40 0x19364 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4ca0 0x22a20 0x1d 0x40 0x1b40b 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4ce0 0x22a60 0x24 0x60 0x114ed 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4d20 0x22ac0 0x19 0x40 0x16dde 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4d60 0x22b00 0x1a 0x40 0x20fec 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4da0 0x22b40 0x25 0x60 0x114f4 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4de0 0x22ba0 0x1c 0x40 0x1ad1b 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4e20 0x22be0 0x16 0x40 0x20ff4 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4e60 0x22c20 0x1c 0x40 0x1f20c 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4ea0 0x22c60 0x16 0x40 0x1d1ec 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4ee0 0x22ca0 0x1e 0x40 0x1a517 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4f20 0x22ce0 0x15 0x40 0x1c92b 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4f60 0x22d20 0x17 0x40 0x11d18 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd4fa0 0x22da0 0x400 0x500 0x15ef5 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd4fe0 0x232a0 0x1000 0x1400 0x1936b 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd5020 0x246e0 0x3e 0x60 0x11d20 0x25300 (2^64 - 1)
    /\ gdesc m 0xd5060 0x24740 0x3e 0x60 0x1dbfb 0x25300 (2^64 - 1)
    /\ gdesc m 0xd50a0 0x247a0 0x40 0x60 0x176a8 0x25300 (2^64 - 1)
    /\ gdesc m 0xd50e0 0x24800 0x40 0x60 0x15eff 0x25300 (2^64 - 1)
    /\ gdesc m 0xd5120 0x24860 0x800 0xa00 0x15482 0x25300 (2^64 - 1)
    /\ gdesc m 0xd5160 0x25260 0x80 0xa0 0x11d34 0x25300 (2^64 - 1)
    /\ gdesc m 0xd51a0 0x25340 0x1e 0x40 0x1d1e7 0x25400 (2^64 - 1)
    /\ gdesc m 0xd51e0 0x25380 0x16 0x40 0x1fce7 0x25400 (2^64 - 1)
    /\ gdesc m 0xd5220 0x253c0 0x1c 0x40 0x21dea 0x25400 (2^64 - 1)
    /\ gdesc m 0xd5260 0x60b000 0x40000 0x50000 0x1c924 0x22713 (2^64 - 1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#,iMp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g00WLS10g00<IS11g00<dS12g007VS13p,1mg00>HS14g001nS15Q!s%-g00>fS16!s4$!s+5!s;3g002SS17O1O1S18O1S19O1S1:O1S1;O1S1<!sA%=!s,%>!s,%?O1!s$1S1@g00MbS1Ag00NBS1Bg00nNS1Cg00VGS1Dg001PS1EQ!u#1!s%$!tN&FO1S1GO1S1HO1S1IO1S1JO1S1KQ14!s[46!uB-6!uW1!sj$LO1S1M!tp,NO1S1O!u05PO2O1Q1AQ1BQ1CQ1DQ!t>&!t]$Q!sD;!tl$R!sD;!tb5!s825!u41!ux&SO1S1TO1S1U!tw5V!s3/WO2O1S1X!tK75!s%76Q1N!sz3O1S1Y!u96g00EKS1Z!t2%[!sD'[!u`@!s%~!s%v!w0$\O1S1]!u~%^!v;5!s$~!s$'2O1g00RFS1_Q1BO1O3O3O3S1`!s/%!s3%aO4S1bQ12Q!~_+DnS1cQ1@!wI$!|<$dO2S1e!wh%g0101S1f!wm$E!{v&gg011TS1hQ1R!y=-!|o$iO1S1jO1S1kO2!y#%!t^'S1lO4S1mO2Q11!s%$!tU'!}K=!~~6n!zgI6!s54MO1S1oO1S1pO1S1qO1S1r!vh5S1s!}B;!te+!~/$tO1S1u!sY%v!sY>!s%+8O1S1w!t4'xO1S1y!|#%z!{vC!uM2!~O/wO1S1{!u>5!uF,|!tkG!#5^1!s+%o!sg%}O1S1~O1S20!t+42!z9$Q1`O3S22!z%+23O4S24!xR/cQ1nQ!yt$25!t\'!yo%gQ1hQ1yQ!yJ626O4S27O2S28!yMJ!s/+>O1S29O1S2:!u,5;!v/I!s+%rO1S2<!sk5=!#7\F!#78$2!t\$?O1S2@O1S2A!xh$2B!sd7JO1S2C!sG%D!#8cN!s5%!#4/9S2E!sy%FQ!wo/GO4S2H!wo12;!wo&I!wo62C!wo8JO4S2KO2S2L!~>L!w_7M!zhK!wW7N!wW>!xx$OO1S2!#=?-!w#9!|x86!s54H!tP3!t\1Q!w6%R!w60SO4S2T!w62M!w6&UQ!vf%VO2S2W!{WM6Q!{O%X!tS5Y!{OL!s/%qO1S2ZO1S2[!ss5\!#3Q?!{J%]O1S2^O1S2_!uv%`!w1L!s%5!uR%!#<A=S2a!tb$!w%/bO4S2c!w%2Y!w%&d!w%&eO2S2f!ziM!vy6g!ziL!vi6h!vi;{O1S2i!vY%j!vYF!zg/!zv5u!tH3!tR/k!vY4lO4S2m!vY2g!vY&n!vY&oO2S2p!#75O!s5+=O1S2!yz$rO1S2sO1S2t!th5u!ztL6Q!zl%v!sk5w!~F/!zDD!zA8!u:2\O1S2x!t83!tB/y!vq4zO4S2{!vq2u!vq&|!vq&}O2S2~!zLM!vQ530!zLLvO1S3!s\&2!si/3!zR;uO1S34!#65F!zI26!s/15Q!#@94S35!s3/6!v_337O4S38!v_130!v_%39!v_%3:O2S3;!#60OsO1S3!#9;43=!#60N!s2%pO1S3>O1S3?O1S3@!s{5A!vy;UO1S3B!vyD!zM8!t]12!#QJ3!tO/C!vv4DO4S3E!vv2=!vv&F!vv&GO2S3H!zWL!vn7I!zWK!vV7J!#9h?1tO1S3KO1S3LO1S3M!sT/!#G|:!zO-3!t<2N!vC4OO4S3P!vC2I!vC&QQ26O4S3RO2S3S!#EvQ2rO1S3TO1S3!#TR43V!vSF!vV+!#M=3O1S3W!yj/!#9?I!}h2!vK12!{B$!#;N3!tB/Y!v^4ZO4S3[!v^2V!v^&\!y{&]O2S3^!y{M!vN6_!vNI!sl'!}c%`O1S3a!ss5b!z3;:O1S3c!#5^L!vk2!s%/I!tC3d!s51e!vi4fO4S3g!vi2_!vi&h!vi&iO2S3j!#5^N!zA%kO!u|4l!zAK!va7m!va;6Q!}f%nO1S3o!}fD!t2+!#:G'S3p!v94qO4S3r!v92l!v9&s!}\&tO2S3u!y|M!v16v!#4yH!u$%!yt$w!sk5x!#5%=!wR$yO1S3zO2O1S3{!z#@!}Z4!tR21;!tM3!tU,|!vd4}O4S3~!vd2v!vd%40!yw%41O2S42!#D'R6Q2qO1S43O1S44O1S45!t`446!v|I6Q!vt647!vt:3XO1S48!vl$49!}mI!x-%!}G14:!vN34;O4S4<!vN146!vN&=!vN&>O2S4?!z4L!v67@!z4L!s%%}O1S4AO1S4B!ss5C!vF-!ytB!te-!t=<]O1S4D!t53!t=,E!vT4FO4S4G!vT2@!vT&H!vT&IO2S4J!#4uN!yl%K!tP5L!ylK!vL7!#?7-!yTK6Q!#k$/4!#?;34OO4S4!#?;14L!uy&Q!uy&RO2S4S!yOM!uq6T!#4]M!yG%!#<H44V!|g:2xO1S4!#mU$4X!#4UE6!t>-!tJ115Q1!#[Q3!tR/!#?>34ZO4S4!#?>14T!va&!#?>%4]O2S4^!#BvQ!#4R$_O1S4`!tX5a!ydL!vi6!#?>;6Q2!|W$cO1S4dO2!#J'P6!u<63y!tM5e!s3/f!vq4gO4S4h!vq2a!vq&i!vq&jO2S4k!zTM!va6l!zTK!#h=54!#?>-!#dl'!}G?5!vM-!vD/!s;%LO1S4n!t//o!t@3!#?T34qO4S4!#?T14!#?T%4s!vG&tO2S4u!#4pO!z2$!#Wn44w!}}N1~!sf3O1S4!#?Y>5Q1j!sL%yO1S4z!sQA!s%-!#_}&S4!#U&%S4|O1S4}!{L=1!wE26!s534c!u35!uH-S50!tmJ!t:55Q3L!sl'!s,&2!t;45!#XQ%`O3S54!xa+55O4S56!xa2w!xa%57!t^'!#jD,4}!#jD658O4S59O2S5:!|RM!y%55;!uyU!s;$!{R/!s|5<!v{@!y6$5=O1S5>O1S5?!sTA|O1S5@O1S5AO1S5B!y+>!tr'!#[P/5!#@8$!wL/DO4S5!#WX15!#nj%5F!wL65B!wL8GO4S5HO2S5I!#FGR!s;/!#X:%S5JO1S5KO1S5LO1S5M!vx5N!wvI6Q!zR7O!vY:4DO1S5PO2O1S5Q!sG'z!t9H4oO1S5R!t71S!~ZL!u%/!s2%3nO1S5T!so%UO1S5VO1S5W!uE5X!|q-Y!xK,ZO4S5!#=h15N!xK&\!#O&$5]O2S5!#V$L!wQ7!#V$I!zR'5!s[$!#:e3O1S5a!vM-!wFB!#5?31!#5W4!#>o3!t:/!#>y$!vN/cO4S5d!vN2!#Ue%5e!vN&fO2S5g!#9|N!{%%h!tP5i!#3yM!vN9j!vN-!#=I+!znA6!s+7!s/$2!#ad3!t:/k!vN4lO4S5!#oA15i!vN&n!vN&oO2S5p!yvM!vF6q!|OO!su-!#:<&!sl%!$,p3S5s!v]M!ys-!#<,0t!v54uO4S5v!v52q!v5&w!v5&xO2S5y!#GoQ!#5h$zO1S5!#lc45|!yeI6Q!v%7!#?I:!#:<$~!sD;@O1S6!#?$>6!uF?15!#@,5!td-61!v{362O4S63!v{2|!v{%64!tS'!#:O,60!#:O665O4S66O2S67!zZM!w;568!w;K!s2%5!#4A7S69!va;iO1S6:!#:M:{O1S6;!#9Z@!#3H'!#:906<!vz4=O4S6>!vz168!vz&?!vz7;!vz8@O4S6AO2S6B!#5~OzO1S6C!v;5D!~^I6Q!#;b56E!v<-!#S[5!$BDL!t6/T!t63!t>,F!t>%`O3S6G!vz,HO4S6I!vz2D!vz&J!#LP$6KO2S6!$1cL!vJ7M!uFL6Q5VO1S6!$Di3S6!#AU-!#ZB42FQ!uP/PO4S6Q!uP2!$0M%6R!uP&SO2S6T!#DIR6Q5J!tb'!#US46!#r0K!uZ7!#r'-!#`D42R!uZ0XO4S6Y!uZ2!#q&%6Z!uZ&[O2S6\!x%J!uE6]!zIU!sx-!s/&!$&%=!t8,^!#38@!s%-5>!sb3_!sbMA!sb3`!#4XE!#YJ/6a!sX;!#6R,!s/,!$Oi46b!}E+!x<,cO4S6!#Cn16]!x<&!$H6%!#5>0`!#5>7fO4S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2Q10Q1bQ1mg00WgS77p,1Vp!$K&$9>S78Q1@Q1ap,2HMg00Y[g00A>S79g00Z5S7:O2S7;g00L@S7<Q!s>%US7=g004;S7>Q!s%&9f0g00UgS7?Q!s%-g00[1S7@g00[OS7Af1Q1@O2Q7AQ1cQ1!s>$lS7Bg00\LS7CQ1!#uK$2S7Df0O2O2!sq+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120Q78O3Q7:O3dQ10g00^3S7EQ11Q!s+J7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2g00^OS7LQ10!sW$KQ!s2,J!s2-I!s2-H!s2-G!s2-F!s2-EQ7LQ7LO4S7MO4!s$/S7Ng00^kS7O!wN$eQ7;Q!xd'`PS7PQ13!w{%b9S7Q!ws%!u}+_g00caS7RO1g00;iS7SQ!s3&dMS7Tg000OS7U!s8%kS7VQ!s3&eIS7Wg00emS7X!s;'fXS7Yg00g7S7ZQ7Zg00gWS7[g00h7S7\Q7Ug00hbS7]Q7UQ1ZO2S7^g00iES7_Q!s<&@O2S7`O4g00ilS7aO7g00jLQ!t6&Q7[O2S7bg00jnf0f2!ui/k`f0f!zA$:O3dg00lL!t8%f1O3O4S7ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00UKS7dQ1Z!th$f0i2;7__arith!sI$;g0124!#5e&!$Kj$7eQ2CO2S7fg012\S7gQ1ZQ7eO2Q!sq%2CO2Q!s<$g00n1Q!sW+hO2pB1000!s+%S7i!sX&7eO2S7jQ7Eg0138!sX%f1O3pB0000i2<2Ha!{P$<S7kQ!sP$!sa'!s{/!sF$lQ1_!xW$Q!x_&Q7T!v{&!xP%Q7W!w6,YQ!x<$Q7[Q!x2'lkS7mQ7UQ7`!w}&!u5%nO3Q7_g00mN!sD$!sA$!un$1KO3S7oO4Q7aO7Q7bQ7c!wJ%!w>%!w5%!u$$cQ1@!v@&hO2f0!w,%i2=6__sat!s6%=i2>!s6%1!s6$>Q7dQ7D!sY$eO;Q1bf0i2?1H!sD$?Q!#6F+Q78Q1eQ1lp,2HM!yT+Q7=Q!#5s/Q!#5n0Q7@Q!#5d$e!#5d+eQ7BQ7CQ1l!#5Z&p!#5Z1!#5-~!#5-37MQ7O!t[$!~g,Q!~b&eQ7Q!tv%!~],!xr]Q7^Q7_Q!xs21dO2S7qO3S7r!xXGZ!vk$!xP'Q7fQ7iQ7kQ!z_b!te'r!te'4!}O%2S7s!z_$Q!zGLe!sc,!zL0!zB%!z8-p!z8,m!sK&?O4Q10Q28Q76!s/$4Q27!zG3nQ23!zG[n!zG,n!zG&23!zG't!zG~!zGENQ7O!t[$!zG5nQ7Q!tv%!zGo!xW%nO2S7u!z9Jn!z9~uQ!#5b%!z%Mn!#5J4!y|4t!y|+24!y|'!yh225Q26!yhZ25!yh+25!yh'6!#:q$vO2S7w!#54~!#54H26O1eS7x!yn325!yn$6O1S7y!#5:uuQ!#5/$z!ytI25!yt~zQ!#4wR25!#4wJw!yy,7!#4w1LQ75!s/$HQ2K!z53;Q2G!z5[;!z5,;!z5'G!#4w&{!#4w~!#4wIG!#4w52;!z/$G!#4wv2;O2S7|!z%J;!z%~|!#4wS2;!#4wE{!y|,H!#4w:IQ2J!yh[I!yh,I!yh'J!#4w$}O2S7~!#4w~!#4wIJO1eS80!yn4I!yn$JO1S8!#C3v|!#4w$82!ytJI!yt}82!#4wTI!#4wJ~!yy,K!#4w1WQ7!s/%TQ2V!z53MQ2S!z5[M!z5,M!z5'S!#4w%83!#4w~!#4wIS!#4w6M!z/$S!#4wwMO2S84!z%JM!z%~4!#4wTM!#4wD83!y|,T!#4w:U!#4w]U!yh,UQ7}O2S85!y^~!y^D!#4^5UQ!#4Vv84!#4V%6!ySJU!yS~6!#4VTU!#4VI85!yX,V!#4V1fQ73!s/$cQ2e!yl3YQ2b!yl[Y!yl,Y!#4V&b!#4V&7!#4V~!#4VIb!#4V6YQ7Q!tv%!#4VtYO2S88!z%JY!z%~8!#4VTY!#4VE7!y|,c!#4V:d!#4V]d!yh,d!#4V%9!#4V~!#4VUd!#4Vx8!#4V%:!ySJd!yS~:!#4VTd!#4VJ9!yX,e!#4V1pQ72!s/$mQ2o!yl3gQ2!#eAZ2g!yl,g!#4V&!#eA&8;!#4V~!#4VI!#eA62gQ7Q!tv%!#4VtgO2S8<!z%Jg!z%~<!#4VTg!#4VE;!y|,m!#4V:n!#4V]!#db+2n!#4V%=!#4V~!#4VUn!#4Vx<!#4V%>!ySJ!#dM}8>!#4VTn!#4VJ=!yX,o!#4V1~Q71!s/${Q2}!yl3uQ2z!yl[u!yl,u!#4V&z!#4V&?!#4V~!#4VIz!#4V6uQ7Q!tv%!#4VtuO2S8@!z%Ju!z%~@!#4VTu!#4VE?!y|,{!#4V:|!#4V]|!yh,|!#4V%A!#4V~!#4VU|!#4Vx@!#4V%B!ySJ|!yS~B!#4VT|!#4VJA!yX,}!#4V03;Q70!s/$8Q3:!yl230Q37!ylZ30!yl+30!#4V%37!#4V&C!#4V~!#4VH37!#4V530Q7Q!tv%!#4Vs30O2S8D!z%I30!z%~D!#4VS30!#4VEC!y|+38!#4V939!#4V\39!yh,9!#4V%E!#4V~!#4VT39!#4VxD!#4V%F!ySJ9!yS~F!#4VS39!#4VJE!yX,:!#4V1HQ6~!s/$EQ3G!yl3=Q3D!yl[=!yl,=!#4V&D!#4V&G!#4V~!#4VID!#4V6=Q7Q!tv%!#4Vt=O2S8H!z%J=!z%~H!#4VT=!#4VEG!y|,E!#4V:F!#4V]F!yh,F!#4V%I!#4V~!#4VUF!#4VxH!#4V%J!ySJF!yS~J!#4VTF!#4VJI!yX,G!#4V1SQ6}!s/$PQ3R!yl3IQ3O!yl[!$#M+3!$#M&3O!#4V&K!#4V~!#4VIO!#4V6IQ7Q!tv%!#4VtIO2S8L!z%J!$#A~L!#4VTI!#4VEK!y|,P!#4V:Q!$<0\3Q!yh,QQ7vO2S8M!y^~!y^E!$;o33QQ!$;gv8L!#4V%N!ySJQ!yS~N!#4VTQ!#4VJM!yX,R!#4V1^Q6|!s/$[Q3]!yl3VQ3Z!yl[V!yl,V!#4V&Z!#4V&O!#4V~!#4VIZ!#4V6VQ7Q!tv%!#4VtVO2S8P!z%JV!z%~P!#4VTV!#4VEO!y|,[!#4V:\!#B-]\!yh,\!#B-%Q!#B-~!#B-U\!#B-xP!#4V%R!ySJ\!yS~R!#4VT\!#4VJQ!yX,]!#4V1jQ6{!s/$gQ3i!yl3_Q3f!yl[_!yl,_!#4V&f!#4V&S!#4V~!#4VIf!#4V6_Q7Q!tv%!#4Vt_O2S8T!z%J_!z%~T!#4VT_!#4VES!y|,g!#4V:h!#4V]h!yh,h!#4V%U!#4V~!#4VUh!#4VxT!#4V%V!ySJh!yS~V!#4VTh!#4VJU!yX,i!#4V1uQ6z!s/$rQ3t!yl3lQ3q!yl[l!yl,l!#4V&q!#4V&W!#4V~!#4VIq!#4V6lQ7Q!tv%!#4VtlO2S8X!z%Jl!z%~X!#4VTl!#4VEW!y|,r!#4V:s!#O^]s!yh,s!#O^%Y!#O^~!#O^Us!#O^xX!#4V%Z!ySJs!yS~Z!#4VTs!#4VJY!yX,t!#4V042Q6yQ10Q3~Q41!yl3vQ3}!yl[v!yl,v!#4V&}!#4V&[!#4V~!#4VI}!#4V6vQ7Q!tv%!#4Vt!|h$\!z%Jv!z%~\!#4VTv!#4VE[!y|,~!#4V940!#B-\4!$#$+40!#B-%]!#B-~!#B-T40!#B-x\!#4V%^!ySI4!#~k~^!#4VS40!#4VJ]!yX+41!#4V1?Q6x!s/$<Q4>!yl36Q4;!yl[6!yl,6!#4V%4;!#4V&_!#4V~!#4VH4;!#4V546Q7Q!tv%!#4Vs46O2S8`!z%J6!z%~`!#4VS46!#4VE_!y|,<!#4V:=!#4V]!$#$+4=!#4V%a!#4V~!#4VU=!#4Vx`!#4V%b!ySJ!#~k~b!#4VT=!#4VJa!yX,>!#4V1JQ6w!s/$GQ4I!yl3@Q4F!yl[!%KO+4@!#4V&F!#4V&c!#4V~!#4VIF!#4V6@Q7Q!tv%!#4Vt@O2S8d!z%J@!z%~d!#4VT@!#4VEc!y|,G!#4V:H!#4V]H!yh,H!#4V%e!#4V~!#4VUH!#4Vxd!#4V%f!ySJH!yS~f!#4VTH!#4VJe!yX,I!#4V1SQ6v!s/$PQ4!$,n24LQ4!$,nZ4L!yl,L!#4V&!$,n'g!#4V~!#4VI!$,n64LQ7Q!tv%!#4VtLO2S8h!z%JL!z%~h!#4VTL!#4VEg!y|,!$,n:4Q!#4V]!$,n+4Q!#4V%i!#4V~!#4VUQ!#4Vxh!#4V%j!ySJ!$,n~j!#4VT!$,nKi!yX,!$,n14^Q6u!s/$[Q4!$,n24TQ4!$,nZ4T!yl,T!#4V&!$,n'k!#4V~!#4VI!$,n64TQ7Q!tv%!#4VtTO2S8l!z%JT!z%~l!#4VTT!#4VEk!y|,!$,n:4!$,n]4!$,n+4!$,n&m!#4V~!#4VU!$,nyl!#4V%n!ySJ!$,n~n!#4VT!$,nKm!yX,!$,n14kQ6t!s/$hQ4j!yl3aQ4g!yl[a!yl,a!#4V&g!#4V&o!#4V~!#4VIg!#4V6aQ7Q!tv%!#4VtaO2S8p!z%Ja!z%~p!#4VTa!#4VEo!y|,h!#4V:i!#4V]i!yh,i!#4V%q!#4V~!#4VUi!#4Vxp!#4V%!%khI4i!yS~r!#4VTi!#4VJq!yX,j!#4V1uQ6s!s/$rQ4!$,n24lQ4!$,nZ4!$,n+4!$,n&4!$,n's!#4V~!#4VI!$,n64lQ7Q!tv%!#4VtlO2S8t!z%J!$,n~t!#4VT!$,nFs!y|,!$,n:4s!#4V]!$,n+4s!#4V%u!#4V~!#4VUs!#4Vxt!#4V%v!ySJ!$,n~v!#4VT!$,nKu!yX,!$,n15:Q6r!s/$6Q59!yl3wQ55!yl[w!yl,w!#4V%55!#4V&w!#4V~!#4VH55!#4V6wQ7Q!tv%!#4VtwO2S8x!z%Jw!z%~x!#4VTw!#4VE!%r5+56!#4V957Q58!yhZ57!yh+57!yh'8!yh'y!yh~!yhEM!yh$8!yh657!yh$8O!#4nvx!#4n%!%y#I57!yk~!%y#T57!#4nJy!yp,9!#4n1IQ6q!s/$EQ5H!z+3;Q5!%#FZ5!%y#+5!%y#&5!%#F'!%y#~!%y#I5!%#F65;!z+$!%#Fw5;O2S8!%y#I5!%y#}8!%y#T5!%y#E8!%y#+5!%#F:5FQ5!&#iZ5!%#F+5F!yh'!&#i&8}!#4n~!#4nI!&#i65F!yh$G!#4nw!%xv&~!ykJ!%#^~~!#4nT!%#^K}!yp,H!#4n1^Q6p!s/$[Q5!#k>25NQ5!#k>Z5N!z+,N!z+'!#k>&90!#4n~!#4nI!#k>65N!z+$!#k>w5NO2S91!z%JN!z%}91!#4nTN!#4nD90!y|,!#k>:5\!$V~\5!#k>+5\!$V~$92!y^~!y^E!$V~35\!$V~w91!#4V$93!ySJ!#k>}93!#4VT!#k>J92!yX,!#k>15gQ6o!s/$dQ5f!yl3_Q5c!yl[!$r-+5!$r-&5c!#4V&4!#4V~!#4VIc!#4V6_Q7Q!tv%!#4Vt_O2S95!z%J!$r-}95!#4VT!$r-E94!y|,d!#4V:e!#4V]!&XK+5e!#4V%6!#4V~!#4VUe!#4Vx5!#4V%7!ySJ!&X$}97!#4VT!&WpJ96!yX,f!#4V1pQ6n!s/$mQ5!%xv25iQ5!%xvZ5!#r++5i!#4V&!%xv&98!#4V~!#4VI!%xv65iQ7Q!tv%!#4VtiO2S99!z%J!#rA}99!#4VTi!#4VE8!y|,!%xv:5n!#4V]!%xv+5n!#4V%:!#4V~!#4VUn!#4Vx9!#4V%;!ySJ!%xv}9;!#4VT!%xvJ9:!yX,!%xv15yQ6m!s/$vQ5x!yl3qQ5u!yl[q!yl,q!#4V&u!#4V&<!#4V~!#4VIu!#4V6qQ7Q!tv%!#4VtqO2S9=!z%Jq!z%~=!#4VTq!#4VE<!y|,v!#4V:w!#4V]!#r$+5w!#4V%>!#4V~!#4VUw!#4Vx=!#4V%?!ySJ!#qk}9?!#4VTw!#4VJ>!yX,x!#4V067Q6l!s/$3Q66!yl3|Q62!yl[!&#d+5|!#4V%62!#4V&@!#4V~!#4VH62!#4V6|Q7Q!tv%!#4Vt|O2S9A!z%J!&#y}9A!#4VT|!#4VE@!y|+63!#4V964Q6!$#XZ64!yh+64!yh'!$#X&9B!#j~~!#j~H6!$#X664!yh$5!#j~v9A!#4n%C!ykI64!yk~C!#4nS64!#4nJB!yp,6!#4n1BQ6k!s/$>Q6A!z+38Q6=!z+[8!z+,8!z+'=!z+'D!#4n~!#4nI=!z+78!z+$=!#4nv68O2S9E!z%J8!z%~E!#4nS68!#4nE!'6x+6>!#4n:?Q6@!yh[?!yh,?!yh'@!yh'F!#4n~!#4nI@!yh7?!yh$@!#4nwE!#4n%G!ykJ?!yk~G!#4nT?!#4nJF!yp,A!#4n1LQ6j!s/$IQ6!'$_26DQ6H!z+[D!z+,D!z+'H!z+'H!#4n~!#4nIH!z+7D!z+$H!#4nwDO2S9I!z%JD!z%~I!#4nTD!#4nEH!y|,I!#4n:J!$I~\6J!yh,J!$I~$9J!y^~!y^D!$I~46J!$I~w9I!#4V%K!ySJJ!yS~K!#4VTJ!#4VJJ!yX,!'$>16TQ6i!s/$QQ6S!yl3MQ6P!yl[!'$>+6!'$>&6P!#4V&L!#4V~!#4VIP!#4V6MQ7Q!tv%!#4VtMO2S9M!z%J!'$>}9M!#4VT!'$>E9L!y|,Q!#4V:R!#4V]R!yh,R!#4V%N!#4V~!#4VUR!#4VxM!#4V%O!ySJR!yS~O!#4VTR!#4VJN!yX,S!#4V1\Q6h!s/$YQ6[!yl3VQ6X!yl[!&-~+6!&-~&6X!#4V&P!#4V~!#4VIX!#4V6VQ7Q!tv%!#4VtVO2S9Q!z%J!&-~}9Q!#4VT!&-~E9P!y|,Y!#4V:Z!#4V]Z!yh,Z!#4V%R!#4V~!#4VUZ!#4VxQ!#4V%S!ySJZ!yS~S!#4VTZ!#4VJR!yX,[!#4V1dQ6g!yc3]Q6!$;mZ6]!yc,]!#4M&!$;m'T!#4M~!#4MI!$;m66]Q7Q!tv%!#4Mt]O2S9U!yxJ]!yx~U!#4MT]!#4MET!ys,!$;m:6eQ6!&5_Z6!$;m+6!'m:&6!&5_&9V!#]E~!#]EI!&5_66e!yh$f!#]EwU!#4e%W!ykJ!$<,~W!#4eT!$<,KV!yp,!&5g'!'}K0!s$UQ11g013\S9X!z\$1@Q1PQ1QQ1RQ1WQ1Yg015MQ7!&1&,S9YO8Q11Q!sY'nQ1sQ1vQ1yQ1|Q21Q!sG22;Q2=Q2AQ2CQ2E!sG7MQ2NQ2P!sG$Q!sG7YQ2\Q2_!sG$a!sG7gQ2hQ2i!sG$k!sG7uQ2w!sh'y!sG630Q33Q34Q2CQ36!sG7=Q3AQ3B!sG$C!sG7IQ3JQ3MQ1yQ3N!sG7VQ3W!ts&3Y!sG7_Q3bQ3c!sG$e!sG7lQ3mQ3o!t1$p!sG7vQ3xQ3z!sh$!wR746Q47Q48Q2CQ4:!sG7@Q4C!sh&4!ws74LQ4M!sh'!u]74TQ4VQ4W!sG$!u]74aQ4bQ4d!sG$f!sG7lQ4m!yG&4!u]74wQ4xQ4zQ4}Q50Q53!sG35;Q5<Q5?Q5BQ5C!sG7NQ5OQ5PQ1yQ5SQ5X!sG4_Q5a!sG'b!sG7iQ5jQ2C!sG$k!sG7qQ5s!sG't!sG7|Q5}Q5~Q60Q61!sG668Q69Q6:Q6;Q6<!sG7DQ6E!w1&1WQ6F!sG4MQ6O!ws&2E!sG7VQ6W!x]&2Q!sG+!sD']Q6^Q6_Q6`Q6aQ6b!sD$O2!s$_eo").
Qed.

  (* [comment removed for export] *)
  Lemma astat_cells :
       rw_cells asegs m 0x65ba90 [C4 (Z_to_bv 64 (V 44%nat))]
    /\ rw_cells asegs m 0x67bda8 [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells asegs m 0x67bdc8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
    /\ rw_cells asegs m 0x16a820 [C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m 0xd5310 [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells asegs m 0xd1eb8 [C8 dso])
    /\ rw_cells asegs m 0x67c230 [C8 (Z_to_bv 64 0)] /\ rw_cells asegs m 0xd4a68 [C8 (Z_to_bv 64 0xd4980)]
    /\ rw_cells asegs m 0xd4980 stdin_cells
    /\ rw_cells asegs m 0xd4978 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells asegs m 0xd4888 [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells asegs m 0xd6190 [C4 (Z_to_bv 64 1)]
    /\ rw_cells asegs m 0xd52c0 [C8 (Z_to_bv 64 1)]
    /\ rw_cells asegs m 0xd6230 [C8 (Z_to_bv 64 0)].
  Proof.
    repeat match goal with |- _ /\ _ => split end.
    - mf V m HM (MCell (ZLit 6666896) 4 (ZV 44)) H. exact H.
    - aimg V m HM 0x67bda8 [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6798792) 1 (ZLit 1)) H. aimg V m HM 0x67bdc9 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
      exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
      apply (proj2 (rw_cells_app asegs m 0x67bdc8 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
    - aimg V m HM 0x16a820 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0xd5310 [C1 (Z_to_bv 8 0)] H. exact H.
    - exists (Z_to_bv 64 0xd1eb8). aimg V m HM 0xd1eb8 [C8 (Z_to_bv 64 0xd1eb8)] H. exact H.
    - aimg V m HM 0x67c230 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0xd4a68 [C8 (Z_to_bv 64 0xd4980)] H. exact H.
    - unfold stdin_cells. aimg V m HM 0xd4980 [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 0xc1e3c); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 0xc1e68); C8 z64; C8 (Z_to_bv 64 0xc1f80); C8 (Z_to_bv 64 0x67c650); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)] H. exact H.
    - aimg V m HM 0xd4978 [C8 (Z_to_bv 64 RSTDOUT)] H. exact H.
    - aimg V m HM 0xd4888 [C8 (Z_to_bv 64 RSTDERR)] H. exact H.
    - mf V m HM (MCell (ZLit 876944) 8 (ZLit 72340168526266369)) H. eapply (rw_C8_C4 _ _ _ _ (Z_to_bv 64 0x01010100)); [exact H| apply bytes_eq_of_unsigned; vm_compute; reflexivity].
    - mf V m HM (MCell (ZLit 873152) 8 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 877104) 8 (ZLit 0)) H. exact H.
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
    exists (repeat (Z_to_bv 8 0) (Z.to_nat 262144)). apply (img_zero_chunk V m HM 0x60b000 262144); [vm_compute; reflexivity| apply rwz_fast; [lia | lia | lia | vm_cast_no_check (eq_refl true)]| lia| lia| lia].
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
    replace (shad 0x67c240) with 2148300872 by reflexivity. replace (shad 0x67c680) with 2148301008 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148300873 2148301001 (fun _ => 0)); try reflexivity; try lia.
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
    replace (shad 0x5fafc0) with 2148234744 by reflexivity. replace (shad 0x60b000) with 2148242944 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148234744 2148242944 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero4 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma astg_init : ASTG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "##nDp%1p%2p%3p'2g00;5g00;iS10g000mS11g001PS12g001nS13Q!s%$g002SS14O1O1O1S15O1S16O1S17O1S18Q18g00<dS19g007VS1:p,1mg015jS1;g00MbS1<g00NBS1=g00OeS1>g017\S1?f0O2g00RFS1@Q1=O1O3O4i202sjpB0120g00VmS1AQ17g00VGS1BQ16g00EKS1CO2S1DQ1?O3S1Eg019RQ1?g01:1S1Fg00>HS1GQ!uB'!s%C5!u['H!s/%!s$3S1IO1S1Jg01:QS1Kg000OS1LQ1IQ1Lg00L@S1MQ1Lf0g00[lS1NQ1JO1S1OO3i211z!uJ$1Q1KQ!s\'Q!sW$Q1If0O3!sE%g00Y[S1P!s>%O2S1QQ1Og01:oS1R!s]$@g00caS1SO1Q10Q1SO1g00dMS1TQ1L!s3%kS1U!s3'eIS1Vg00emS1W!s;'fXS1Xg00g7S1YQ1Yg00gWS1Zg00h7S1[!uJ%hbS1\!tY$!w4$]g00iES1^Q!s<&!to$_O4g00ilS1`O7g00jLQ!t6&Q1ZO2S1ag00jnf0f2Q1Pg00A>S1bg00Z5S1cO2S1d!v#$bg00k`f0f2O2Q1cO3dg00lL!tM%f!y3$S1ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4g00UKS1fQ1C!t}$f0i257__arith!sI$5S1gO2O6Q1NQ1?O1g01;MO6O3Q1Mg0000S1hQ1?Q1JO3S1i!x-$hQ1J!s+$9Q!{Y%Q!z$1g00>fS1j!s4$j!s%43Q!sA?4!z?9!zK1k!s51lQ1<Q1=Q1>f0Q!|?$Q1Df0O3O2Q!|k061n!z#$6!u>1MQ1hf0!uZ$!sE'P!sE%!}Y$SE!sx$!s~&!v%&mO2S1ng01=E!s>0oO6!sw%Q1n!s9&pQ1pg01=gS1q!x>$0!ta$p-0i272cspB1127S1r!{x%!wK$>bS1s!sP-!sA$!s4%O1S1tg01?Ip-0!s%%g01?gS1uO4S1vO4S1w!wc,O2Q1qQ11Q12Q1HO1S1xO1S1yg0038Q!#4z$zpB1!xZ${!tn$r!s5'|!tE${O1S1}Q1s!sC%!tt'Q1wO4S1~!t9%O1!t5$0g01@ES20O1Q1{Q1|!sq&21!u8&20!u8$22!sv${Q1|Q1}Q1~O4S23Q19g01ADS24!sR'Q21!si'5!sY$!s=+Q22Q23O4S26g01B1S27Q25Q!s4%gS28!sR03Q28!t>'~!s2$!uB%w!s2$!w--vg01C^!s1$ug01DOO3O4!s$&3Q19O4Q1:g01E@S29!t1+1:O2O8!{s$29Q1{!w@%O8Q1l!s7$LQ1lO2!zf+!z8$mO2S2:!z`,!sD-n!sD&;!sD-24!sD$!ty%!s-'i281l!yW$8S2<i291a!s4$9S2=!vM$=Q2<!wA$!s[$s!sf3Q1tQ1tO4S2>O4S2?Q27Q2=Q2?!v5$!sc$2>!vA-!s^-g01ElS2@!zV,!vB'<!sI%2:Q2;!u,$hQ18Q1=i2:2b!{U%:S2A!s/$6S2B!tf$hQ2A!|H%!tw&!tN$1MQ18O1!u8'O4S2CO4S2D!tw$BQ2D!tk$!sc$2C!s2$!s^+!tR$!v]&!th&!w?%ng01F[!~Y+!}#$GF!tH&nQ1Jf0O6Q1mQ!x<&8!wT$O!wq+!s-+!xo%!s9/O2O:O;i2;5lemmapB012;f0g01H5!#6+'l!t&$yg00<IS2EQ1fQ1lg00M8S2FQ1xf0O2S2GO2g012\S2HQ2Gg00DnS2I!sd$NQ1n!t:$2!sJ$IcS2J!#3y&hQ!sx'Q!ss%2O2S2KO2S2LQ2HQ2KQ!sl'f0O1O2S2MO2O2!#5P$f0!v@$oO6!sm3!sP$NO2!sj$N!sj'OO2S2OO2O2Q2J!{M$OQ1L!sb33O2S2P!sb&P!sb%!u[%Q!tI+1f0Q1IQ1RQ1Ig01J?S2RQ2EQ!u+,!t:$SO2!s<1I!vZ$1JfS2T!#;-&S2U!v;%S2Vg01KC!sV$S!s\2Q1Lf0i2<1x!tO$<!u/$TQ1Cf0!tb&<S2WQ1IO1S2XO1S2YO2S2Z!w:$Kl!st$LQ1Pp-0Q2LO2Q1M!s1%Q2LO3eO3g01LRS2[!v6$!tI$1Lf0!t;&!s4$Q1Lg01M7Q2Hf1f0O2O1i2=1y!sJ$=!sP'KQ2KQ!#AL$2KO2Q2OQ2Zg01MU!t$&!s%/2I!t4/!s19!sJ$!s%$P!tP%N;!t[+N^Q2I!t[&4O2i2>1m!s]$>!#;b&l!s%$!#C'$lO2Q1OQ2Yg01OBS2\!zE$!t]+N!s%$!t]9h!sj'!zF&!s>'JQ2XQ2!#BA$!sr+F!sa0NQ2Wg01Og!yH$IQ1QO<S2]O<OBO<O6f0O4Q2VQ2RQ1i!#E=&!#@n$Q2UO3S2^Q2[!t+'!#3y&N!#:w+hQ1hg01PT!sc+f1!sI$!tx$3!sZ%!vB$3g01Q1!vM&3!w}01?!tC+!u_'!s4$O2!uZ']O<S2_f5O4S2`Q2^g01QTS2a!s[&!#C=$!s['S2bg01R9!{J,cg01R[!{t$H!s<'!u#&2UQ1IO3!|:%1f!vB$C!sD0CO3!|/%d!s5$LQ1gi2?2z0pB212?i2@2H!s2%@i2A4cstr!s4$AS2ei2B2E!sC%Bi2C3Ha!s3%CO2!#3>$!|v3!t}$f!#3+'yQ1BQ1xQ!~q$1y!td$zp,1mf0O1g01S5S2gQ17O1!vq&9g01SW!#6>$V!#M{$09>S2h!#EP&!#E,-!#DK02iQ!#LvJ!#Eu1!sA24!su%jO1S2!t10!s$?S2lp,2HMQ!#I\,ZUg004;S2mQ!s%%1bf0g00UgS2nQ!s%-g00[1g00[OS2of1Q2iO2Q2oQ2l!z+$2!sO+i2D1fi2E1wi2F1vi2G1ci2H3lo'i2I3hi'n0112D00093012912E12F2!s1%6!s9=612G2112H12I!sA'!s-3!wg$DQ2hO3!#K~$Q2PQ!{5$Q!{0'2bQ2cQ!z$,LQ1@Q!#O$01UGQ1Lf!|'$!#Nz&1Ue!#Mb+XQ1Y!s%$Zg01VIS2p!sB7Q1V!s=9!#7&$!#3[$lO2S2qQ1^g01Vm!s9$4O2S2rO4Q1`O7!skA2rg01WPS2sg00lk!s9$qQ1_O3S2t!sh&O7Q2gQ1YO1Q!tv]!x]$1^Q!tfLQ2s!sa'lO2!tY+O8Q1aQ1e!#PB$!#P6$!#P,$i2J4__x1!x1$JQ!#=N,f0O2Q2Hf0Q!}m'!s?$2i!wh$2Hf1!t2%2!#Hj$pB112Jf0!#>,%8O2f5O!t9%5!#3V$!#3P$!#3H$!#3?$O:f3g01X7f3O1O6i2K2Ha!sA$K!s+'0!s+'9g01Yh!#3Q$!#7|%2^Q2_f1O4S2u!z&?!z#1Q!#U|%!y{'!yFH!#3EL!s2-2jO!~~Hv!xS&q!xS+!wr9!wE$v!z{$f0!vxAQ!v0&!sl%BS2wQ!vB}2tQ!#X`+!#\_L!#UR3!#6RNx!{D+!vL@fQ2x!vLF!#7A+1[bg01]Ig01_5O1g00QHS2yQ!s%~!s%~!s%%g00Qg!vsE!s$~1O1g01`MS2zg015MQ1lQ2vO2O1Q2zQ1IO1O4!#90$O6!zg~1]!|vL1C!|vI!#\3/fQ2Mg00n1!{m'!#>o%{!s6$HO1S2|O2S2}!#N%&!#d:0fQ2QQ!sC+1!v#@g0124Q2{Q2|!#Mj$1CQ2{O2!u2&!s</}!#7I,000!sH'{O2S2~g00^3S30g0138!sv%f!#BQ$!sW$012KQ2~Q3!s]+!st/12K!#3@eg00mN!#;:,!u<$xO3!~>J}!wl,i2L6__sat1!s6$Li2M!s6%!s_%M!x4=O!#Q'$Q2w!#d8$nQ1oO6O8O2i2N1H!sM$NQ1?f0O6i2O1E!s8$O!#d--;!#ZZ,?Q1E!#bW0eO4o").
Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1_init : atx_cells1 m.
  Proof.
    clear HAT. unfold atx_cells1, AATX, AATX_CALL, ACOV_HOOK.
    repeat match goal with |- context [(6798216 + ?b)%Z] => let v := eval vm_compute in (6798216 + b)%Z in change (6798216 + b)%Z with v end.
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - aimg V m HM 0x67bb88 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0x67bb8c [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6798224) 4 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 6798232) 8 (ZLit 6798240)) H. exact H.
    - aimg V m HM 0x67bba0 [C8 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6798248) 8 (ZLit 772644)) H. exact H.
    - mf V m HM (MCell (ZLit 6798504) 8 (ZLit 508116)) H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1w_init : atx_cells1w m.
  Proof.
    clear HAT. split; [exact atx_cells1_init|]. unfold AATX. split.
    - aimg V m HM 0x67bbb0 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0x67bcb0 [C8 (Z_to_bv 64 0)] H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma aincb_init : rw_cells asegs m AAEF_INCB [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. unfold AAEF_INCB. aimg V m HM 0x60afd4 [C1 (Z_to_bv 8 0)] H. exact H. Qed.
  Lemma alibc_init : exists cdt thr sec tm1, rw_cells asegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
  Proof.
    clear HAT. unfold ALIBC.
    mf V m HM (MCell (ZLit 6798792) 1 (ZLit 1)) H. aimg V m HM 0x67bdc9 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
    exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
    apply (proj2 (rw_cells_app asegs m 0x67bdc8 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
  Qed.

  (* [comment removed for export] *)
  Lemma atrun_cells0_init' : rw_cells asegs m 0x60afd0 [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. aimg V m HM 0x60afd0 [C1 (Z_to_bv 8 0)] H. exact H. Qed.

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
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#&wFp%1p%2p%3p%4p%5p%6p%7p'2p'3g000OS10Q!s%'g00UKS11g01a>S12p,2rcO1f1O2Q11f2f4O2g012\S13f5f4!s=%5f3!s/$g00DnS14f6g00>HS15g001nS16Q!s%$g002SS17O1O1S18O1S19O1S1:!s{$bbS1;!sw&Q1;O2g00L@S1<!tf$11TS1=f7Q15Q!sv'Q!se%>!sv%?O1S1@!s]$EKS1AO3S1BQ1Bg01dES1Cp,1Vg01f<S1Dg01h4S1Eg00QgS1F!s|1!s%Hg00>fS1GQ!s%N!up&HO1S1IO1!s$%S1J!s,%K!s8'O1S1LO1S1M!s8,!s$7S1NO1O1!u3$G!s%R!t%4S1O!t05O3S1Pp,2HPg00Y[S1Qg00A>S1Rg00Z5S1SO2S1TQ1<Q!s9%US1Ug01iaS!w3$kNS1WQ1PO1Q1DO3Q1SO3dO5g01mDS1Xp,1VQ1PO2Q!we%Q1DQ!w[%HS1YQ!s%3F!tv%ZO1S1[O1S1\O1S1]O1S1^Q1A!u~$JO1S1_O3S1`!u-$Q!tl'Q1UQ1VQ1WQ1`!t]2Q!tX'`!tX2!tM1^O1S1aO1S1b!tW%c!tC'H!vH%d!t@<d!t@;d!{a$o2S1eg007VS1fp,1Vp,1mg009>S1gg020bg022OS1hQ1hg024;S1ig025gS1j!zz:?!xE'k!s/'lO1S1mO1g027SS1n!vo%2Q1iQ!sl&kO1S1oO1Q1nQ1cO1S1pO2O2Q!t3<!s%>!z-26Q!{F/!s$ES1qO1O2S1rQ!ul$!tt%g029?S1sQ!uC%t!ty&!u>0s!u>&uO1Q!u6^!s%2G!sJF!tb$v!u4%w!uG5xO1!s$MS1y!uv%zO2S1{p,2HM!yp/g004;S1|g029]S1}Q1{O1Q1g!yz+7g005hS1~Q!yi,Q1{O4Q1e!s90gg02;LQ1rQ!t:$20!t:4Q1|Q1}Q20!t02Q!t'120O4g01:QS21Q10Q14g02=9S22g02>aS23Q!#9H'Q1:O2S24O2S25Q10g02?>S26!sv%mf0g015MS27!z7d!s%Dv!wSE!s$AS28f0O2S29O4i201zpB0120g02@^S2:!w+%4!v,%BRS2;Q1m!~\%!zv%2;Q1o!s7%cO1S2<!zr%qO2S2=!s`%!sJ$t!s[3uQ!sR'yO2!sO$5Q1NO1S2>Q!vy%?Q27Q28Q2?O2f1g02BoS2@!wM4Ag02CPS2B!xa$0Q1:Q1AO3S2CO1S2D!s<'!s\,!t_%:!t4$Q1=!sw4EO2O3pB1000S2Fg02CiS2G!sM4HQ13Q1A!s4&Ig00<IS2JQ11Q1AQ2EO2Q13Q2E!sG$O2!sw'Kg02DPS2L!sw4M!sw$!u4$2S2NQ2J!s7&!sr%1!sr$A!sr/Og02E7S2P!sr4QQ2C!up&24!v-$!sZ'Rg02E]S2S!sZ4T!sZ-E!sD,!sa,U!sr$!sD%0g02FCS2V!sj'!up&!#4Xa!s%+!{W;6Q1L!{<E!s$CS2W!uW-!v{$!v+-!u:kO!tWE!s$22S2XO2S2Yp-0p-!#FY+!#Fb-MbS2Zg00caS2[g02GoS2\g02H[S2]!w_%IDS2^!sW$[O2S2_Q!s?$Q!s:&ZO2S2`!s4'!#@%%2S2aO3O3S2bg02ImS2cQ!su'JYS2d!s1%KBS2e!|t%O2S2f!sl'FO2S2gO3S2h!t;1]O2S2i!sq+KkS2j!s1%LT!sG$s!#E0$2S2kQ2`O3S2lQ!t<$Q2fQ2aO3S2mO3O3O3g02M5S2nO2O2g00RFS2oQ2[O1O3S2pg00;iS2q!s8$g02MaS2r!sm$r!#HR$UGS2sQ10f4O2S2tf2Q!s5%6O2S2uO4S2vf1!sT%!s@&5O2S2wf3g00dMS2xQ10O1O4S2yO4S2zg00dkS2{!s=$g01UeS2|g00emS2}!s;&0fXS2~g00g7S30Q30g00gWS31g01VIS32Q!sQ&Q2~Q!sG$Q31g00eIS33!sB:h7S34!xz%hbS35!u#$WO2S36g00iES37g01VmS38!w$$!|D%!#I5$39O2S3:O4g00ilS3;O7S3<g02N?S3=!t?7f8O6S3>O7S3?g01S5S3@Q3!sK$|!sV7!s=;!uE9Q!u@$Q!u;%1AO2S3Ag01WPS3B!s<':O2S3CO4Q!t|%DQ!tO'!v\9Q!u>:9O6S3E!tVB!vP%!#4-$!vP&FO2S3GQ3BQ!tS-HO7O8Q!v$Xg02NcS3I!vDVCg02OGS3JQ3A!tY&O6S3K!v0,!se@:Q3Jg00lkS3L!}:%OnS3M!t%%!ur'7O2S3NO3S3OQ3GO3!t6'!udD!tJ?g02PQS3P!t9$L!s+-M!xl-5Q1wO1S3QO2S3R!wR-!~~%3SO3!sW1mO2S3TQ!{M,!sO&UO3S3V!sT35Q1>O1S3!|8$X!s\'8O2S3YO3S3ZO3!sQ-xO1S3[O2S3\O3Q3JQ3:!v$&!w3JAQ37!u\'!}Y%>O2S3]Q!v{%^!ya+_O8S3`O8O8O8g00jL!s|+3!uD$ag00jnf0f2Q!#Qc,k`f0f2O2!#FM$g00l!t9$1Af1O3O4S3bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:i2;4__p!sz%;!#;$:!#?/%2Wf4O2f6O2Q2IQ2Jf9Q13f7!~l&c!#A:&Q2Cg02Q4S3d!#@4%3e!#@R$f7!#Cp'f3O2S3ff!xZ$g!#@^&!#@y&7!#E|+3Qf4!#Eu%mf5O2!s2%3Wf6O2S3hO2Q3[O2f7O3!#Cl%14Q2>f4O2S3i!ta'!s+8124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;S3jf0!t0%f2O2S3kQ2Xf2!#@1+!#Gr$^O1S3lQ2<!#H%'f3f1f7f8p,3HATO<i2<7__arith!xS$<i2=2H4!s2$=i2>1r!s1$>i2?1q!s1$?i2@2H3!s2$@i2A2H2!s2$Ai2B2H1!s2$Bi2C2H0!s2$Ci2D1H!s1$DQ2AQ2FQ2HQ2KQ2MQ2OQ2QQ2RQ2TQ!#Dj0Q!#De,Y!xt:ZQ2[Q2\!#?4&!#?%%Q2j!s+$kQ2_O3S3m!s=4aO3Q2h!#>p$!sf7!#?}$\O2S3nQ2`!sM%!#@z%Q2a!s/'gQ3n!sB%nO2!xx%!#?S&Q!#?K%Q2zQ!#><%!#;RR!#:bD!#3bEG!#3I'oQ!#:/^Q!#97O!#7`0CQ3UO3!#8wQ!ui]Y!#7&'>!#7/,!#?XW!#:&:RQ3N!#91+TQ3SO3S3pO3Q!#8p$!#8]Y!t75T!t70!#9o$oO2S3q!tB$!#:++qO2S3rO3S3s!#9J,]!w@$S3t!w>+!s$%Q3aQ3b!#8C$!#87$!#8-$!#7~$!#7v$!#7n$!#7f$!#7^$!#7V$!#7N$!}G:I!#OI&Af6O2Q13f6!#74%u!#74'!#6{'6!#6{+4O2S3vf7!#S\+!so,5O2S3wf8O2!#7483!#74'!sl$xO2Q!#7,4!sV$3x!#W1$!#7]%1q!#VS$2>!#7b$y!#7Df!#7;$3lQ1_O2S3z!#79-Q3lf3!#72/7f8f<!#70%;!#6}$!#6w$!#6r$!#6m$!#6g$!#6a$!#6[$!#6U$!#6P_!w{-!#4b$!#4`+!#LL,2O2S3{f1!s5&3O2S3|O4!#5%'!{6G^!|V'!#@p$8O2S3}Q3^O3S3~O3S40!zp-!s+/p!{^'q!{,$O3Q3rO3!#DJ<tO2S41Q!#D24uO2S42!sk+!s;%yO2S43O3!#4C'!{{MQ!{Z,!yq'2>f0O2S44!#\~%44O2O2S45!sF&!{P&mf!#^N'f2!zC0!#^A&!sG+u!sG'y!#9R$!zA5f0!#=n0O3!yXYO9Q!#bv'Q25!#_8&5O2S46O4eg02QQS47!#X\,1S48g02S7S49!s=1:O6!st-48!v-'8O2S4;O!zL%!~9'!vQ$<Q13f0Q4;!vP%=Q!#e3$2!wm%<g0038g000mg001PS4>!#ul$4?O1S4@O1S4A!#md$2T^S4BQ14!#Ft$O1O1g02V;Q4@g00VGQ4?!#PM$4CO2S4DO!xI%0g01IcS4!|1$48!to&3kQ13f2Q29!wC%0120f!td$!uY%!u9'1!#5=$1Q46!#>@$!|r8!|u=!s+%tf2Q!#V:'f1Q!|sTs!#:K0tQ3YO3S4FQ3s!{[%JQ4F!{OT!#8L$!u=0!#dX%!{;10!{;+1!{;+S4G!#7P,>f!xK$Hf3O2S4IQ4G!sO$4IO3!#6Z:f0f4Q24!{J/O4!{H-!#f4'4Q2=!t9&2?!t6%JQ2=!t/%JO3Q!xI%!sN2!tW$K!sN$S4LO2!uS&!yc%Q4Bf0O1O1Q!y=,f5Q4L!#F>\!#;x81!#FD4!#ES$^O2S4M!#Ep,a!#E\1g!#F43!#^O$!#_`$5!#Zn,4NO2Q2_O3!sk&!#F/'!#F,6!zN%!#]|,wf3!#8L%7O2S4OO4!zY-!#FQs!#YrHHO2S4P!#Ye/!#FY~!#FY&G!#FY,OQ4P!#FN~!#FN+S!}m+!sS@S!v,$~!v,+!t`~!#FU+!#_+8:O6S4Q!#HK}U!#HK/Y!#58$!s6%XQ3:!s6%!#HS&G!#HS3!up]!tb/^!#?P%!tp/V!#@A,Y!#@A'O3S4R!x4H4R!x4$!uk441!uk/42!t+'4!#@M+!#IT+!#IV`i2E4__x!s:%E!s+$:!s+$;!#4s?IQ2Jf8Q!#Yl+S4SQ!#Y^62O2S4Tf8!#Ia63O2S4UQ13f3!#>v&H!#S`&!sJ'7O2S4Vf;!#J,:6!#J,'!sP$W!#Z>'8!sn$3[O2f9O3!sw+!#:C/5O2S4X!#L&$!s:$4W!#:w%8!#:w'O2S4YO2Q13Q4Y!#;M,tf7!#CA'8!#CA2!#Jt:!#JzNE!#K$$!s+$;f0Q3zQ3k!#J~1!#D@/<f3f7f8f:fA!#K&%>!#<-,!#DPN2Q4Kf0O6!#<g+!#;n'!uu$5!#BO&Q4DO3ei2F2Hi!sS$FQ48Q4:O!z$%Fi2G1i!s1$G!{0$=!sr448f1!sr-!vB-Gg00WLS4Zg02V]p,1mfBfA!x9$g02XFfBfAf@f?O4S4[Q2J!#E^-7f@O1Q27Q47f?O1!s7&O2S4\O4S4]g02Z4!su$2S4^O2S4_O2g02[Z!sf'B!#~U$47Q27f!$5+$!#gq$4`O1S4a!s8/b!{|$ApB0000fBfAg02]K!v$$;!sr'4bf0!#Fi01f0Q47fCO1!#EG&!sF&14Q22Q23fB!#~f%S4c!sX%Q25f0!sT'S4d!#@,N@fI!su$Q!#B$&fJ!}\+Q23fJ!#Th$4eO2Q1=!s5+f!}o/G!s=&!#UP-Q1=fK!sS&g!|6&g!$$o/Q2L!sH&Q!$$Q-1=fL!s^&hO2Q11Q4h!$$[/Q2P!sH&!$#l,3fM!s9%!$$O+Q2S!s;'!sN+1=fN!s9$fN!sM,3!s:&!sG&O!s3+2@fMQ1@O2S4iQ!$+d+@!$+d$4jO1S4k!vT&N!vT'@!sw&@!~[%=!s2+!$%T'4lQ2G!s=&S4m!$+K&!s4$n!v_0O!s<&o!v_&o!sq&!so'pQ2L!sK+q!so$@!#LK%r!vp'@Q1=fP!sJ&s!vp&s!$+M04tQ2P!sK+uQ4j!vv,Q!s<$!$+G-4vQ2S!s>&S4w!sT,1=fR!s<$fR!sS,xQ23!s=&S4y!sM&S!s6&z!w,&U!s6&{Q!vo+V!vo0V!vo-!s2%S4|!vr/}Q2G!s@+~Q!vg2W!s?%50!vg%50!vg151Q2L!sK+2Q!v\2X!s?&!$I5$Q53!v\154Q2P!sK+5!v\0Y!s<&6!v_/57Q2S!sA+8!v_0Z!s<&9fZ!sV,!}@$!s@';!sP&[!s6&!t9%!#K,P!#J^&!#Jz/!s/$3n!s/'!#jO'`!#ii,hO3S5=!#J^$!#Jb'!#J`<!s+/wf7!#R<,2!s='!s8%f3Q4OO4S5>O4f!se2!sH&7Q2uO4f7Q2t!#KD~!#KDJ6!$FN$2S5?!#~005@!#KL~!#KL&!tS%9O2S5A!#k26SO3S5BQ5?O3S5C!#KhK!vT]!#G^E!#|l&3!$2e$5D!vQ+EQ4Q!#Nz~!#Nz85DO3S5!#X_&O8S5G!#Ks_4PQ37Q5A!#K12!#LgWGQ37Q4P!vA+H!uYJ^!#lh0!xv$I!uY-J!#J?h!#J7P!#I|-6Q!#|H,!#mB-8O2f;!#m793vf9!#8=,5KQ11f7f8O2S5LQ5LQ11Q3y!#I6%7O2S5M!#H@E!#HF^13fG!#@6$5N!u7&@O2S5Of@fGf`f^!#H`+fAfHfEfFfLfMf[f\O!#H7$<i2H3H2!#Gu$Hi2I2r!wG%Ii2J2q!s2%Ji2K3H25!s3$Ki2L3H2!#^>$Li2M3H2!#fm$Mi2N3H!x/&Ni2O3H!xB&Oi2P2r!s2%Pi2Q2q!s2%Qi2R3H2!#}3$Ri2S3H19!s3$Si2T3H18!s3$Ti2U3H17!s3$Ui2V3H1!u$%Vi2W2r!sf%Wi2X2q!s2%Xi2Y3H1!u$%Yi2Z3H1!u$%Zi2[3H1!u$%[i2\3H1!u$%\i2]3H1!th%]!s+$!#KY%i2^3H1!t$%^i2_2H!ts%_i2`2H!tr%`!s+$!#op&11Q25Q4cO2e!#H4'9fBO1O6!#KL&!#Gx%!#Gf&f0!#IJ+B!#I8,5P!$C&%!s5&Q!#H`9Q4`!#Ha&5R!sy%!#H|+C!y;&SO2Q14f0!sw/T!sw,@!#IM%!#HV+C!#HV+!sc%=!sr+U!#HL0C!#HL7D!sS&V!#A&%V!#HL3D!#HL7!$Je$S5W!#@|%W!#HL3E!#HL4F!#HL6F!#HL4!|A'XfG!#HO-!s='!#jK$=fH!s6&Z!t,$@Q27fH!vW,!vG1Q27fI!vt/[!#L/-Q5[!un&Q1=!s3,!v]-!s;'!v^2Q27fJ!s}/\!tb&]!vn&]!vn3Q!sI&!vo2Q27fK!so/^!so&_!w#&_!w#3Q!sI&!w$/Q27fL!sl/`!w86Q!s<'!w9-Q27fM!s_/a!sI%5a!wG-Q!s<'!sY+N!w5310Q4iQ4lQ4mQ4pQ4qQ4tQ4uQ4vQ4wQ4xQ!#IS$!#II$4{Q4}Q4~Q51Q52Q54Q55Q57Q58Q5:Q!#FA$!#F7M!#F41!#F'4!$K?+lQ!#Eu$S5b!#EvP3|f6!#Ev=6Q2uO4!#Es4tf6Q2wO4!sc/!#Es~>Q!#E6~!#E6+!#cj$!$@~'8!yR%c!$@F,!ye&dO3S5eQ3JQ!#E=~!#E=&5EQ3E!uv~!uv'!#G{$!#DJ,!#CS_5AQ3BQ5c!#hR3!#CPJ5IQ5d!#n#,!$19m!#CB@!#fP$7Q!$105Q27f5!#3+-4Q3f!$130IQ2JQ4Vf:!#C\<!#g$,S5fQ13f6f7!#5o$4X!sJ$y!t2,O!#dsj!#CM+5NQ!#C9%_f`!#C//ZO!#dJ$!#dV$!$?`$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#AI/!s+$^!s+$_!s+$!#A634cQ14Q5R!}^/gO2eQ4aQ49Q4`O1S5hO6!#AV3!#@f$!#@S'5TQ14!#c7$O2S5i!#A61!#c8&Q!#iu%2Q23Q5P!#:}%jO2!y40f0Q29O2S5k!#A+,!#Aq&!#=d+5P!#A-,j!#=M%P!#=M6P!#=M:C!un/l!t]&m!#=M%m!#=M4l!#=M:D!so/n!so&o!#=M%o!#=M4n!#=M7E!sl/p!#=M7p!#=M7F!s_/q!#=M%q!#=M/q!#=M1G!#=M5!#g4L!#=w~!#=w%Q!#=n75b!#=?1S5r!#=B1!$97$!#=G04Q2tO4f4!#<i~!#<i'5E!#{0:6O6!#:1~!#:1&e!#:1n!#9N%cQ3CO3Q37!#=o,6!s%j!$woO!s$%S5sO2S5t!#;oP!#|x&5d!uA&!#;z&!#@T%}Q5I!$=9,!#<%]!$F03!#Wf-4O2f5!#;m74!#;m04Tf5!#4z,11Q14f4!~>&!#ki%!#z''3O2S5u!#<V1i!#{_%3iO!#yR<!#;Q<:f0Q5NfGf_fAfHfLfMfXO!#SR$!#;4~!#;4y5g!vI$5Q46O2S5vO2e!#U?'4aQ5h!#:w'!#:O$4<!#9u$S5w!#v$PF!#k8%x!#nd+GQ!#nd-G!#nd,!s2'!#@l+yQ2G!s=&S5z!#na2H!s?&{!#:F%{!#na1|Q2L!sK+}!#na2I!s?&~!#:;%~!#na060Q2P!sK'61!#na/J!s<$!#n^-62Q2S!s>&S63!#n^/K!s<$fK!sS,4Q23!s=&S6!#3K$=fL!s6&6!vY&!#uD%67!vY,O!vY0O!vY'4o!vR-68Q2G!#u8&69!vR0!#t{$3Q4s!vH16:Q2L!#t{&6;!vH3!#tf%6<!vH%6<!vH2=Q2P!sK+>!ur,4y!vA0?Q2S!#u,&6@!sM-zfS!sL,AQ23!#uC&6B!v:&T!s6&CQ1!#R^Jp!#pg>!#QX%4!#p-$!$D102y!#;XD3?!#Nm{!#pZK!#m%%6D!$<}3S6E!#RJ~1!$\[1OQ6DO3S6!#<U5!$jY&!#N3jQ3jf0Q5OQ2Xf@!$16<Af1fEfF!$e@&!t:$!s+%!#6z~!#6zI1AQ25!#6o-!#J815kg00n1Q4!~_'G!#Is+!#6yK5xQ5yQ5zQ5|Q5}Q60Q61Q62Q63Q64Q!#3z$!#3p$67Q68Q69Q6:Q6;Q6=Q6>Q6?Q6@Q6AQ!}8%!}-5g0124!tq,!%0=&4N!#<y%!$&{%6I!s?&!u;%!#<Z+S6!#4B'NO2S6Kg00^3S6Lg0138!t#%f1O3!$2$$i2a2Ha!u{$aS6MQ6KQ6L!sf&!t$0!sF$N!t{$!$O\2sQ10f!|?$O!$OGH40Q37g00m!sv$!#Cr$!uV$4>!%@R$3S6!#sr&!{FA!xG&45!t{'124f0fCO!sR%<i2b7__sat!s]&bi2c!s7&!#lg$c!s+$!#>v~!#>vJv!u9$!zz+O:!w2$!x:$!$6@$f!$+^$f0Q5Q!#=n$QQ4@Q4C!{'$!x:$d1s!v6$dg02_RS6Q!v>%g02`@!s1+a5O3S6R!#Su%O4Q!sM'Q6RQ4bO4!zM22aZS6Sf@!z6&TQ5OQ6I!#>j+B!#;8/!zC'UQ6S!sA&S6V!sT%fBO2!sa0D!sF&W!sd3X!#9q/!#eH2_!$+;6gO3O3S6Y!#e=I!$'p'3|!#dv,3{f3!#N~-S6Z!#:OC!#9c9<!#N_:5O6O7S6[!#MH`GQ37Q3N!#}tg:!$pf06\!#:IIA!tR0S6]!#:1W!#L50!{X%2W!#3W$^!%Vd%f3!%W5&3f4O2Q4U!yF/!#4S,!#K'4:f0Q2XfD!#{H,Ff3fAfBO!#y>$<i2e!~r%!#xA%ei2f!s7&!u0%!%#2$D!$^G06TQ6UQ6VQ6XQ6HQ6JQ6MQ!#5x8!#5n,!#R|\3N!#R|'!#QIRNQ37Q!#6P'!wgC!wO$1!#xm%!#Ol,f1!#8`24f0fGf@O!se%!#>E$e!vP%i2g!va&!#6f$gi2h!s7&!#|m$!$}0$DO<Q4ZQ4[Q4_Q4ZQ11f@fBO!$M2%fAf?O2S6_!s5$!#Ik&!#47$!$@E$6`!sA0?!sA/aQ2JQ5OQ11f?!u:$S6bO2S6cO2S6dO2S6eO2!xB=!zM&!$ci7!#[E$!#3,&!xKaN!$X`/S6f!xC+6f!|ZIS6g!|N'1f0!|7'1f2!ws1!|$%S6hf0fFfDfAO3!w~5!{P&4ZQ6_Q6e!{Y>gQ!sp$CfEf?!spB`Q6d!sp<!#88>!#vQ/a!#vA>!#7ND!wc;o!#6:`A!#]E,@O2S6i!}R36]O8S6j!#^aD!#8abNQ!%;$-S6k!t?D!#87+6kO8S6l!#7ge3kQ6IQ3k!#=a&m!s/%!#8#+2O2S6n!%gn$<Q10f!}g'oQ11f4f5!s?+!%N@-!#8>]Q6Wf1f3f<fB!#\F/!zg5aQ6c!zgI!zp;!$ia%aO2S6p!$En23nQ2b!$EAU!#~I-6!#@?0!s+&u!#Sp/6!$E+a!{WE!#y44!{GG!#U2D!zrE!#hd@!tk:!srW!$kS$!$A6K!$@a,!|U'!#TOk!z783wQ!|j/6nf7O2Q6oQ5LQ13!$?5$Q!$?5%<!$c7%!|u$q!|_>!|qI!%+R82XfCfEfF!}10!$86$@O2f2f3f;f?f@fAfB!$`D/!}>45OQ6b!}>F!}2+6Y!|^B!#Id%!#=V,2!#q]N!#IZS4O6!#HchN!#9D6!ykN!yS-2JQ6^!%Fz$1f2f1O2!#7L'!x\:!xD%!#G_,Df3fBO5!x&<!#B'>!#G;rN!#G0/S6r!vA,r!#FaHf0!#FY,5s!#FY3Cf=!#FY6!ub%O4!s$'Q4[eQ4ZQ4]Q4^Q!%fz%!$dF'@O1Q4\f1!$c~2@!#~8%S6sQ5wQ2@!s8&S6t!$Al+AQ!$cD-!%db%6uO2Q1=!s5&!#hn-vQ2G!sL+w!$Ay2!$Bq$S6x!#hx$6x!sf&!sd'yQ2L!sK+z!$#g/5U!#\k$5U!#hn1{Q2P!$CO&6|!$A{/D!$#B2S6}Q2S!$CP&6~!sT,5WfE!sL+7!sd$!$C>%7!vS%=!$B\%S72Q!#_i~!#_i%!$=QB!%$f'!%Gd'iO3!#F16l!#>'&!#>]'!%`u&!#>[4!#W|/mO3O3S7!$]--!#>mJ!$=y+!$=_%!s=%tf3!$>323{!$=~P!#ka\!%ZSU6iQ!%ZN174!tM+!#XiC!$\106iQ5?O3!#lO,9O1O2S75!%$}M!#lh~!#lh$!u-$6!$&1i75!v^0!uTD!#[:,_!#@MqB!%W^B6^f6O2Q4jQ!%W5'76!#Iz+!#w?%f7!$$a$O!$=$/f:!$}7,Q5fQ6qQ11!$<f$S77!#5U%!%FGA!#A#U!s+$;!#pA'3f@f2fW!$Xu/1f8fEfFfOfU!#@~/!#p8~!#p8L6s!$VR%@!$;z$@!$;z,!$wd0AO!$wd26sQ!$w?R!$Rs$!#:y+H!#:y/!$S%$O2Q5Z!$Ud0!s?%!#:i2!$x4$S78!#:i$78!#:i/Q2L!$xV'!#:c,4f!#:c$4f!$;22!$x@'!#:],!$x=%79!$:|0!$x3'!sQ'4hfL!sF,3!$ws&!#:T$!$wm&!$P|~!$P|A!#:W@6p!#:W'!$pL/!#:W<!#R?%bO2!sU-!s{13nO3Q7!$pd0!#:\J!s+%sQ10f8O2f8!#R4,!s2/2Q!$pj=8!$#b$8!#SG+!$<B/!#Rv[!#9wJ4P!#9w5!#9r%>O2!#:#+G!#:#':!#:#M!#8\:!$%6C4Q!$Su~!$Su+!uv%!$SG~!$SG-!#N?8;!$@TH!$p2a7:!#<S8!$nV-!#<1eEi2i4__x!s:%i!#<EG!s%%!#<568!#<5913f!#6F15K!$>Q/9O2!#M$$1!$>Q-!%:g-5O2f:!$>K-!sG$!#6A$Q11f8f9!#Jg%M!$>O%8O2!#=0K!#=6N!$oG$i!#=B2NQ5Of3f@fGf2!$o;38!$S4'Vf\O!%8B$!$?$~!$?$y25!#=r9!$/<06s!y:$!#rG%!%8U$@!$#L$O2Q!$R}3!#Qo'?!y:&S7;!sg+!sD&6uO2S7<Q27f0Q7<!so9!$Sn-!sR$Q6s!sS+!$ST+6tQ6vQ6wQ6yQ6zQ6{Q6|Q6}Q6~Q70Q!#O~$7!%4G&F!#?C1!$@W':Q5YO2Q5X!#?<0G!#?<45Z!#?2$5Z!#?23H!#?24!#?`$1Q78!#?23I!#>_2e!#?$1!#?S24g!$?g+Q79!s9$h!uO$!#B>N!$<v$!$?w+U!$?w/!%3Y$!#V6$!s2'!v//!s:%!$?x0|!v/%4|!$'f/Q2L!%3`%!$?r/!%3S$1Q50!v/4!%3P$!$C+/X!#wN+!v6,X!sN21=!%2t%fY!sM+56Q10Q59!uk&\!uk2]!uk0]!uk-]!uk6]!uk51=f^!#q~$7=!#E2%=!uu4^!uu51=f_!s^&>!y0&>!v#4_!v#5`!v#7`!v#5a!v#%!$oL-!s:&!sG&b!s3+!$WI>10Q!$W1?!$/;'!#V3'5Q2w!#Ak_!%0;nIO2S7?!#<['!#>887O6S7!#@u~!#@u&7!$BH,5BQ7?!&1ki!t#$!$'kT!$V6&!$U}$5IQ3^O3!$VA-3t!$VA+3t!$VAh!#?x$!#n`6!#6Z$3wf6!#>p45Q!$j}$6!$V6/f5!$V--5uQ27Q3iQ5u!}z%4Q4X!%R`&XO!$V#V!#>^$!$V,'dfAfHfOfLfMf^O!%&g$<i2j3H3!uw%ji2k2r!$$i$ki2l2q!s2%li2m3H3!%'M$mi2n3H2!se%ni2o3H2!#y[$oi2p3H2!$3'$!&2[$!#?-~!#?-s14Q6sQ27Q7;Q6s!#=6$!$W50!%PF%9f?!#?F$!#?V0O9!#qy>!yI7!%Bm3!$<|K!#OO&5!#P2/!#{p0!#53%5!#{cI!#4\W6!$;P/Q7@!#rdb!}p%S!$7a4S7A!t$aSQ!%=5lNQ3B!%el-!sr^!%>u$!$@#K!%>H-!ww96fg02bK!tA9>!xUY}!tr17AO7!%bL0!#6Ma!#OA=!#~%$5!#5~&f!$p$%!#tw&3!&,;&3!&pw&7!s/$5LQ2JQ77g01R[f<!#A$%28!sU%!sp$7!sp,O!%`2H!#6oI!#N='!#PX'F!tC+!%6<&>O2O2!$#%$!$BH-EfFf3f>!#~u'!$zc-!#~u1^e!#@6$i2q2Z!#6'$qi2r1!#5p$ri2s2Z!s2%si2t2W!#7e$ti2u3P!%<A%ui2v2P!%=g$vi2w2P!s>%wg02bop,1mf;f:f9f8O5ei2x2H!w}%xi2y2H!x7%yi2z3H5'!s3$zi2{2H!xV%{!s+$=!s+$@!s+$A!s+$Bi2|3RHI!s3$|i2}3RLO!s3$}i2~2h!#UE$~i302lopB0130o").
Qed.
End HandoffFacts2.
(* an earlier development run 727298f3: argv[0] / argv[1]'s pointer words now come from asan_argv_facts r (AS/MainFactsAsan
   cbff83f6; r = the kernel build's rseq bit, amain_at's argv-facts conjunct), not from asan_mem_facts. *)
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

(* an earlier development run 727298f3: the strings block of 727298f3's entry block (StackLayout.build_stack_bytes): the argv and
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
  Lemma rng_image_sh : forall lo len, 0x7fffa000 <= lo -> lo + len <= 0x800c7c00 -> rng (fp_ok lz AL) lo len.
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
(* an earlier development run 727298f3: ArgPack over 727298f3's strings block (StringBlock above): the same conclusion per argv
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
