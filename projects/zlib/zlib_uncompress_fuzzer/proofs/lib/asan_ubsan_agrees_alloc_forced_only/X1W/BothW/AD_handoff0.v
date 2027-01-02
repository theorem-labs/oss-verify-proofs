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
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MainExport MainFactsBoth. From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X1W.AS Require Import MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.X1W Require Import BothMain.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import BImg ABytes StdioFiles Stdio_kit Stdio_iface F_syscalls AExit F_module_dtor AHarness_iface ADriver_iface.  (* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From Stdlib Require Uint63.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require HexScanFast RwZeroFast.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AD_handoff0 () := KReplay.lz_vm "#$TII47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3!u><6option!uA/5Lists7ListDef6Forall00I99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS:MainExport5mfact00C!t;~!t;+8!t;$_ok!t<z5BothW4BImg5bsegs!uL}=MainFactsBoth>both_mem_factsK!xk15Logic2ex01I!s@;0!yG<4list!sF4!s`%3and!x&|3Lib4Step8rw_cells!|K>Z!{~I1!xh~hW:StdioFiles:file!u+%!vx=bool!v]|4Spec5!t`$9so_active!t:~!t:&;stdout_initC56Stdlib6ZArith6BinInt1Z3add!x;@1!tw~c6Prelim7zlength!v2~!v2&6so_buf!t7~!t7&8so_first!yj~!yj-lbf_nl!#3Z9q00!xn<4landC!#;t?;bv_unsignedK!#4J@2I!#4/|5Cells4cell00K!t6~!t6-5!uf<3nat!#5?-!sE71!vLB1C!#>7:!yP$nC!#>x;!|=~!|=08to_bytes!yV<2leK!#6T@2!ytA7Z_to_bv!v&<repeatK!#;;;1C:!xzyX1W!#9C$;AD_handoff0:aimg_chunk!#=r9q!xf?!v0$1C4!vl&!ua%4List7existsb!xc<4andb!#7n<le!sC=6of_natC!|C~!|C$:cells_size!#4974True!#HH-!sB41!tr~!tr%8!tr%wf!t8~7InitMem:rw!|M%_b!uN~!uN%;!uN%!t=$I!yv'9micromega:ZM!s1';!y4%!tS$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#CD<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!v#E3!sIE7!#4d<pow!#=a~!#=a,1!t6~!t6/4!#7+<modulo!sF<>pow_pos_nonneg!#<a=!#IE<:pow!sf'!#Mv~=F_!uD$e_dtor5gdesc!xT=sub!t\~hW=ADriver_iface6ASTAGE!t@~!t@3:!t@%_LEN!u{34Znat5Nat2Z3inj!y3=to_natC!#;a68eq_ind_r!t'9Z2Nat2id!ug~!ug3<!ug,_Z!#@\6=!#C<$_!#F#%!uL+7Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=implI4ELinuxProcessSemantics?!s<2<MemImageType7Segment00!tp?@r!uS,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#D#~!#D#%?!#^f&_image0!~586!~5%!#<p5;Zify!u1&7rew_iff!#6\<max!sjB9and!|`%!sOB!ta$ff!sLB5mkrel!#4Y8iff!z?$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z!#40,!t~<app!so?@!#M7$_!#7'$_eq!uS87iff_sym!#82=7inj!wt7!sI-9i!#=xC8max_spec!#Zo8or!#MZ3!#ml42!{Mz!#l60:mimg_cover!#Jg?2!#JIE8!sJF5!#EDD2!#HhH5!~e~6MStateC!#X%%_!#_#,C;!#WS~!#WS17CANSEC48rwz_fa!#bk{2AS;HexScanFast5scanP!t:~!t:-:byte_zeroIC6!t?,!t8?6images9AsanUbsanG!s0+_seg!#T`%003C6!#9N'!#j6%6Cyclic5Int63<Uint63Axioms4of_Z!yi~8RunConst4ATO!vz{4LibA6Shadow4KEND!#_A~!#_A3=ho_pfact_find!yU}!#wW0?both_pure!#wX%!#65~!#65&5!u^$01I!t;~!t;30!x;~!x;5<!x;+eqb!#:%~!#:%'8p!$#9~!#;?4!zh+!yH~!yH-!$&|$9!t;~!t;,4zexp03!t:~!t:34!t:~!t:31!t:~!t:32!#|J?3!zi~!zi,9m!}>'!zh~!zh48!#:BzSpec9AsanEmbed6ASHOFF!#M4<div!#=,}3Mem5wr_at!#t4~!#t44!tA$_sub'!#O~=ul!sC<7div_mod!#LV73no!#b@<=mod_pos_bound!sMAneg!sM25!#N6$PreOmega1Z;div_0_r_ext!sL>mod!sL+!x<y6Common7RunDraw:atop_range!#Jn5!#p\:3!#KBC5Psatz06!sOK2!tLN2!s{K5!sOK7!sOK4!#NV=3Pol!#p>7!u>;1!#PY?3!#P5E!sJG7!#P6H!#rjE!#QKE4!#Tx75False!$9-~!#6%-4shad!#JX~!#JX%8shad_!#6v~!#6v$2wa!#XTC1!uf~!uf':unpoisone!#kI~hW9Stdio_kit6hull64!uR~!uR'7app_blk!t9~!t9'B!ve,_of_zeroC<!#<B~!#<B1!#X{&=H!s7%Facts27sh_sub0!#h2D;!#k>&it!#h`EBPreOrder!#ih,!#<::;le_preord!#}F79SatDivModCZ_mod!#b<%!s,&!#5`E6!zu~!zu/7shclean".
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
  aimg V m HM 0xd5958 (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x67d400 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) H. exact H.
Qed.

Lemma stdout_file_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> stdout_file m stdout_init.
Proof.
  ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#$@Mp%1p%2p'2g0000S10g000OS11pB100!s4$mS12g001PS13g001nS14Q!s%1g002SS15O1O1S16O1S17O1!s4%8O1S19O1S1:g0038Q12Q13Q17O1S1;O1S1<O!t<,3Zg004;S1=g005hg007VS1>f1f0O3g009>S1?!s0$;5S1@Q1:Q!s~$;OS1A!s4%Q1Ag00;iS1BQ1<O1S1CQ1CQ1A!s+$Cg00<IS1Dg00<dS1EQ1>f5g00>MS1F!uH/>kS1G!s7'!s/2G!s/-!s+/!ux&H!us%!s$AS1Ig00?PS1Jf3g00ACS1KQ11g00AcS1Lg00COS1MO1g00E=S1NQ!to-!ta-4!s;4!ts/G!t|-HO1S1O!tiE!s$%S1P!t@14Q18!sE/QO2S1Rg00EZS1Sn010!s#$20100S1TQ!uE$Q1LQ1MO1Q1NQ1Pg00F8S1U!u^%GcS1V!sD$O2S1WO2Q!sm0!zP$X!sm3P!sK6YQ!vY'I!sM'F!vF4G!v==!sG%!v8+S1ZO!v5>[!v54!wC5!s%%!sm>!u93\!uP$Q!t%$5O1f2!uI+K7!uI0!t-%!z$&]!s,%^!sC$G!s%~!t?'_!uH=!s$E!uj01S1`f1O;O4Q!}D$LcS1a!uh%M=S1bg00M[S1cQ19f3O2!{c46!s~,S1d!yR$O3Q1DQ!~2&!z+%NES1eg00NeS1fg00PMS1gg00R5S1hQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%Dg00RTS1iO1!s$~!s$fS1j!sKE!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$ES1kf0O2g00S3S1lQ1fO1O3S1mO4Q1DQ1a!#mN$SSS1nQ1<g00T2S1oQ11Q!#i6,p!#nb%TRS1q!s?+1S1rO3!#ci$V=S1sQ1WQ1QO2!s}$K!#iN&g00VYS1tO3!s>$BQ11O!t++Q1l!s6$O3!#p7$O2S1uO2S1vO2O2O2i208bufbytespB0120O2i214tail!s6$1O2i224mode!s6$!sZ$35flag!sW%3g00W9S1wQ19Q1FQ1]!uJ%xQ!#ps&!#pO'!s/-!#eB&4Q1IQ1JQ1xQ1TQ1XQ1YQ!#iG6!#fn+!u[$1Q1bQ1c!tA$xO2Q!#fD'S1y!t'0PQ!wQ%!ue&!uY'!uQ'!uI%Q!u3&SO2S1z!u-$!t}:3!t}FQ1z!t~1y!sf0!t`@g00W_S1{Q1<!tc$;!tc&|Q1jO3S1}!tk-!sz'2!tbLQ1}O;S1~!tf52!tf:Q!tY&|Q1kO3S20g00X>S21!s^&1!tJ-S!s%'[!tJ6^!tJ%22O4S23!tM3!#qR$eQ1fQ1gQ1kQ20O2Q!|],24O4S25!|`+Q!|[$Q1iQ20O3Q1q!{M+1S26O3S27!sR$sQ1U!yC$!sD&2!|M$S28!|P'tQ1tO3S29!|I0l!s-0!|I'S2:O2S2;O2S2<O2S2=!~V$XYS2>f2f1Q1?Q1IQ22f0g00ZQS2?Q1Kg00ZkS2@O2S2A!tE%g00[KS2BQ1=!s%'Kf0!t[%!s%+g00[gS2Cg00\ES2D!w1$O2Q2DQ1NQ1Ig00\bS2Eg00]BS2FQ22O!uY$S2Gf0O2O2!sq+i241fi251ai261wi271vi281ni291ci2:3lo'i2;3hi'n011240009301251261272!s1%8!s9=81292112:12;!sA'!s-3!yh$4Q1?O3Q2@O3dQ!{V$^nS2HQ1DQ!s+~!s+L1aQ10Q1j!|}%2IQ2HO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2!yn$RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_!yi$_JS2`Q21Q2HQ2_Q!s2,^!s2-]!s2-\!s2-[!s2-Z!s2-Y!s2-X!s2-W!s2-V!s2-U!s2-T!s2-S!s2-R!s2-Q!s2-P!s2-O!s2-N!s2-M!s2-L!s2-K!s2-J!s2'I!s5$?!wc%O2Q2`O4!s$Qg00_fS2a!|6$eQ!}B-aPS2bQ1>!|c%c>S2c!|[%!ze'1lg00dkS2dO1Q1BQ2dO1g00eWS2eQ11!s3$f5S2f!s3+SS2gg00g7S2h!s;'gbS2ig00hAS2jQ2jg00haS2kg00iAS2l!#z^$ilS2mQ11!#8F$2ng00jOS2oQ!s<&IO2S2p!uE$k6S2qO7g00kVQ!t6&Q2kO2S2rg00l8f0f2!u_/ljf0f2O2!uM%g00mV!t8%f1O3O4S2si2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>Q1sQ1S!tc$f0i2?7__arith!sD$?Q1lQ!vQ/Q!vL&Q!vG&Q2g!u,,iQ!v3$Q2kQ!v%'n5S2tQ11Q2p!ut'!$-C4!$#;/S2uO2O3Q2og00nX!sb$!s_/!$#o$2vO2Q19O3S2wO4Q2qO7Q2rQ2s!ul%!u`%!uW-NQ1IQ2u!}P$o;Q2v!su$8!#6j$xO2f0!uf'sQ2GQ2xO2eO;Q23f0i2@1H!sD$@Q21Q1yQ2=!{,$!xN%Q1yd!{E$5Q2<Q!#9<,PQ24f0!x&+Q!#8zAQ2CQ!#8p$P!#8p+PQ2EQ2FQ24!#8f&y!#8f1!#8:~!#8:5!#6[&kQ1kO3!~/-k!~/&Q2a!t|$!}T,Q!}O&PQ2c!u?%!}J,!yr]Q2nQ!|`,PO2S2z!xwGS!sS$!x],!tQ`!{@%z!tT'QO2S2{!zz$Q!zUIRQ!z;4y!z;,5!s?&!z6$27Q2;!w4$CQ26O2!s:$8Q2:!veh{!vZJQ!t|2EQ!#Lv%!#B{&O!u~%eQ28eQ29!u#$!#Bq0O2i2A2_H!yu$A!#8'+Q!#Dx-IQ!#F`0!#Df5p!#Df%rO3Q1u!#Fo$O2e!su'i2B2HM!t3$Bi2C1m!s1$Ci2D1V!s1$Do").
Qed.

(* [comment removed for export] *)
Lemma canary_seg_bytes : forall k, (k < 8)%nat ->      (* [comment removed for export] *)
  segment_byte_at (seg_bytes Tgt_zlib_uncompress_fuzzer_both_segment_003) (0x67cd38 - 0xd3000 + N.of_nat k)%N = Some (Z_to_bv 8 0).
Proof. intros k Hk. do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma canary_wr_at : forall m, wr_at bsegs m 0x67cd38 8.
Proof.
  intros m. split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
  destruct (m (wa (0x67cd38 + i))) as [b|] eqn:E; [discriminate|].
  rewrite wa_unsigned by lia. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 (0x67cd38 + i)); destruct (Z.leb_spec0 (0x67cd38 + i + 1) 0x3b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x3b000 (0x67cd38 + i)); destruct (Z.leb_spec0 (0x67cd38 + i + 1) 0xcd000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xcd000 (0x67cd38 + i)); destruct (Z.leb_spec0 (0x67cd38 + i + 1) 0xd3000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0xd3000 (0x67cd38 + i)); destruct (Z.leb_spec0 (0x67cd38 + i + 1) 0x67f000); cbn [andb]; try lia.
  replace (seg_writable Tgt_zlib_uncompress_fuzzer_both_segment_003) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_zlib_uncompress_fuzzer_both_segment_003)) with 0xd3000 by (vm_compute; reflexivity).
  replace (Z.to_N (0x67cd38 + i - 0xd3000)) with (0x67cd38 - 0xd3000 + N.of_nat (Z.to_nat i))%N by lia.
  rewrite canary_seg_bytes by lia. discriminate.
Qed.
Lemma ssp_guard_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> rw_cells bsegs m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
Proof.
  intros V m HM. mf V m HM (MRo (ZLit 6802744) 8 (ZV 45)) H. unfold ssp_guard.
  pose proof (cellw_bytes 8 (V 45%nat) eq_refl) as (Cb & Cs & Cwf). change (cellw 8 (V 45%nat)) with (C8 (Z_to_bv 64 (V 45%nat))) in Cb, Cs, Cwf.
  split.
  - split; [cbn; split; [exact Cwf| exact I]|]. cbn [cells_bytes]. rewrite app_nil_r, Cb. exact H.
  - cbn [cells_size]. rewrite Cs. apply canary_wr_at.
Qed.

Lemma errno_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> rw_cells bsegs m 0x65cc54 [C4 z64].
Proof. intros V m HM. aimg V m HM 0x65cc54 [C4 z64] H. exact H. Qed.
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
    HexScanFast.scanP (HexScanFast.byte_zeroI Tgt_zlib_uncompress_fuzzer_both_seg_bytes_003) 64 (Uint63.of_Z (A - 0xd3000)) (Uint63.of_Z n) = true ->
    rw_bytes_b bsegs A (repeat (Z_to_bv 8 0) (Z.to_nat n)) = true.
  Proof.
    apply (RwZeroFast.rw_bytes_b_zero_fast bsegs Tgt_zlib_uncompress_fuzzer_both_segment_003 Tgt_zlib_uncompress_fuzzer_both_seg_bytes_003 0xd3000 0x67f000);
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
  Lemma sh_tab12 : forall i, 0 <= i < 32768 -> m (wa (2148243512 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2148243512 32768 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero4 : forall i, 0 <= i < 2148243512 - 2148235312 -> m (wa (2148235312 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148235312 (2148243512 - 2148235312) HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero5 : forall i, 0 <= i < 2148301576 - 2148301440 -> m (wa (2148301440 + i)) = Some (Z_to_bv 8 0).      (* [comment removed for export] *)
  Proof. exact (mzero_cover V m _ 2148301440 (2148301576 - 2148301440) HM ltac:(vm_compute; reflexivity)). Qed.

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
  Lemma astat_shg31 : exists j, rw_cells bsegs m 0x800b9838 [CB (Z.to_nat 40960) j].      (* [comment removed for export] *)
  Proof.
    mf V m HM (MFill (ZLit 2148276280) 8192 249) F1.
    eexists. replace (Z.to_nat 40960) with (Z.to_nat 32768 + Z.to_nat 8192)%nat by (rewrite <- Z2Nat.inj_add by lia; f_equal).
    eapply rw_cells_join; [apply (zrun_chunk 2148243512 32768 2148243512 32768 (mzero_cover V m _ 2148243512 32768 HM ltac:(vm_compute; reflexivity))); lia|]. rewrite Z2Nat.id by lia. norm_addr. apply (fill_chunk _ 8192 249 F1); lia.
  Qed.
  Lemma astat_shd : exists j, rw_cells bsegs m 0x80012b8a [CB 256 j].      (* [comment removed for export] *)
  Proof. mf V m HM (MFill (ZLit 2147560330) 256 249) F1. eexists. apply (fill_chunk _ 256 249 F1); lia. Qed.

  Lemma gdesc_init :
       gdesc m 0xd5c50 0x22760 0x4 0x20 0x1d202 0x22780 (2^64 - 1)
    /\ gdesc m 0xd5c90 0x22840 0x26 0x60 0x19aaa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5cd0 0x228a0 0x17 0x40 0x1fcd3 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5d10 0x228e0 0x1b 0x40 0x21dd6 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5d50 0x22920 0x14 0x40 0x14bfa 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5d90 0x22960 0x19 0x40 0x13a96 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5dd0 0x229a0 0x14 0x40 0x1e2e8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5e10 0x229e0 0x13 0x40 0x1937f 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5e50 0x22a20 0x1d 0x40 0x1b426 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5e90 0x22a60 0x24 0x60 0x114ed 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5ed0 0x22ac0 0x19 0x40 0x16df9 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5f10 0x22b00 0x1a 0x40 0x20fd8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5f50 0x22b40 0x25 0x60 0x114f4 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5f90 0x22ba0 0x1c 0x40 0x1ad36 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd5fd0 0x22be0 0x16 0x40 0x20fe0 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6010 0x22c20 0x1c 0x40 0x1f1f8 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6050 0x22c60 0x16 0x40 0x1d207 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6090 0x22ca0 0x1e 0x40 0x1a532 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd60d0 0x22ce0 0x15 0x40 0x1c946 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6110 0x22d20 0x17 0x40 0x11d18 0x22d60 (2^64 - 1)
    /\ gdesc m 0xd6150 0x22da0 0x400 0x500 0x15ef5 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd6190 0x232a0 0x1000 0x1400 0x19386 0x246a0 (2^64 - 1)
    /\ gdesc m 0xd61d0 0x246e0 0x3e 0x60 0x11d20 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6210 0x24740 0x3e 0x60 0x1dc16 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6250 0x247a0 0x40 0x60 0x176c3 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6290 0x24800 0x40 0x60 0x15eff 0x25300 (2^64 - 1)
    /\ gdesc m 0xd62d0 0x24860 0x800 0xa00 0x15482 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6310 0x25260 0x80 0xa0 0x11d34 0x25300 (2^64 - 1)
    /\ gdesc m 0xd6350 0x25340 0x1e 0x40 0x1d202 0x25400 (2^64 - 1)
    /\ gdesc m 0xd6390 0x25380 0x16 0x40 0x1fcd3 0x25400 (2^64 - 1)
    /\ gdesc m 0xd63d0 0x253c0 0x1c 0x40 0x21dd6 0x25400 (2^64 - 1)
    /\ gdesc m 0xd6410 0x60c1c0 0x40000 0x50000 0x1c93f 0x22703 (2^64 - 1).
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#,ipp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g00X>S10g00<IS11g00<dS12g007VS13p,1mg00>MS14g001nS15Q!s%'g00>kS16!s4$6!s=+!s2$6Q!s>0!s+&g002SS17O1O1S18O1S19O1S1:O1S1;O1!s$%S1<O1S1=O1S1>!s;'!s$,S1?g00NES1@g00NeS1Ag00oXS1Bg00W9S1Cg001PS1D!tb-!s%+!tK&EO1S1FO1S1GO1S1HO1S1IO1S1JQ14!s[4!uE/6!uc-6Q!sj%KO1S1L!tp,MO1S1N!u05OO2O1Q1@Q1AQ1BQ1CQ!t>&!t]$P!sD;!tl$Q!sD;!wD2!u-2!s//!u1%!ux&RO1S1SO1S1TO!w'6U!s1,VO2O1S1W!tK:!tE8M!sz7X!u96g00EZS1Y!t2%Z!sD'Z!t;76!s%~!s%~!w0$[O1S1\!u~%]!v;5!s$~!s$'2O1g00S3S1^Q1AO1O3O3O3S1_!s/%!s3%`O4S1aQ12Q!~\+E=S1bQ1?!wI$!|<$cO2S1d!wh%g011@S1e!wm$D!{v&fg012hS1gQ1Q!y=-!|o$hO1S1iO1S1jO2!y#%!t^'S1kO4S1lO2Q11!s%$!tU'!z&4!{@/>O1S1m!uf3S1n!zoI6!s54LO1S1oO1S1pO1S1qO1S1r!vp5S1s!}JA6!~7&tO1S1u!sY%v!sY>!s%+8O1S1w!t4'xO1S1y!|/%z!~`@!s+>6Q1wO1S1{!u>5!uF,|!tkG!sv+!t,/o!sg%}O1S1~O1S20!t+42!zA$Q1_O3S22!z1+23O4S24!xZ/bQ1nQ!y|$25!t\'!yw%fQ1gQ1yQ!yR626O4S27O2S28!yUJ6Q!yM629!uwI!s+%rO1S2:!sk5;!vh;6!v\-!#70$2<O1S2=O1S2>O1S2?!xX$2@!sd7IO1S2A!sG%B!t,=!ts2!s8+!#4#9S2C!sy%DQ!w_/EO4S2F!w_129!w_&G!w_62A!w_8HO4S2IO2S2J!~6M!s2%!v4$KO1S2L!u'5M!zhK!wg7N!wg>9O1S2OO1S2!#=%-!w79!{t86!s24G!tP3!t\1Q!wF%R!wF0SO4S2T!wF2M!wF&UQ!vv%VO2S2W!{WL!vf7X!{WL!s/%qO1S2YO1S2Z!ss5[!#3I?!{R%\O1S2]O1S2^!un%_!w%F!vl/6!w+32!#<A=S2`!tb$!vy/aO4S2b!vy2X!vy&c!vy&dO2S2e!#:%N!zi%f!tP5g!ziL!vq6h!vq;{O1S2i!va%j!zdR5!s516Q!#:?$!s$9S2k!va4lO4S2m!va2g!va&n!va&oO2S2p!z\M!vY6q!z\L6Q!zT%!#=A3S2!#=?-!z+E!v=2!vX55Q1[O1S2t!t83!tB/u!vQ4vO4S2w!vQ2q!vQ&x!vQ&yO2S2z!#6#O!s5%!|i$!y%$|O1S2}!t`5~!zDLrO1S30!s\$3!si/32!zJ;uO1S33!#6,C!}y=!uH,!#@1'S34!u;3O1S35!vw336O4S37!vw2~!vw%38!vw%39O2S3:!zJM!v_53;!#6$N!s2%pO1S3<O1S3=O1S3!#R/3S3?!vq;TO1S3@!#9xO!y/85Q2O!tE3!tO/A!vn4BO4S3C!vn13;!vn&D!vn&EO2S3F!#5uO|O1S3!#;Q3S3H!zWK!v^7I!#9h?1tO1S3JO1S3KO1S3L!sT/z!za:!vq-3!#FG/S3M!vK4NO4S3O!vK2H!vK&PQ2!z[$QO2S3R!z;L!vC7S!vCF!vF+=!sf3O1S3T!yb/j!}^C!su-1!}d:2!{:$U!t:5!tB,V!vN4WO4S3X!vN2S!vN&Y!ys&ZO2S3[!#D]Q2{O1S3\O1S3!#>N3S3^!v^I!ss'!}k%_O1S3`!ss5a!z3;:O1S3b!}kG!v~/!w/8H!tA1c!tR3d!vy4eO4S3f!vy2^!vy&g!vy&hO2S3i!zIM!vi6j!zIK!vY7k!vY;6Q!}^%lO1S3m!}^D!t2+!t&-n!v14oO4S3p!v12j!v1&q!}T&rO2S3s!#4yN!y|%!#>>3S3u!#4yH!sk%!yt$v!sk5w!#5%=SO1S3xO1S3!#Ui$3z!z#C!}m4!tR/!#eN$S3!#Un7S3|!vo4}O4S3~!vo2u!vo%40!yz%41O2S42!yzM!vg543!vgI6Q!v_644!v_:3UO1S45!vW$46!}XI!xa+!}7347!v;348O4S49!v;143!v;&:!v;&;O2S4<!#ChR!s%'3{O1S4=O1S4>O1S4?O1S4@O1S4A!u~5B!zLL!s%%}O1S4CO1S4D!ss5E!vs-!z4E!t'+!#954!s%%\O1S4F!t53!t=,G!v|4!v\$I!v|2B!v|&J!v|&KO2S4L!z9L!vT7!#VWK!vD7!#VW-!yyB!v2+!#k3+4O!ul4PO4S4Q!ul2!#U]%4R!ul&SO2S4T!#4pN!yJ%!#=R3S4V!#4pM!yB%W!sk5X!}7:2tO1S4!#l\$4Z!#4hE!w4-!tJ215Q1!#Zw3!tR/[!vi4\O4S4]!vi2V!vi&^!vi&_O2S4`!yWM!va6a!yWL!vY6b!#;f<2!|B$cO1S4dO2!#J6P!vX2!s/$3x!tG/e!tZ5f!va4gO4S4h!va2a!va&i!va&jO2S4k!#CDQ!#4x$lO1S4!#el44n!zTK!#hH54o!vK/@!#4hN!vZ56Q1KO1S4p!t//q!t@3r!vW4sO4S4t!vW2!#i]%4u!vW&vO2S4w!z:M!vG6x!}uN1~!sf3O1S4yO2!#Mg>i!sL%zO1S4{!sQA!s%-!#`0&S4|!s/'}O1S4~!{T=1!w=26!s534c!u345!xl-S51!tmJ!t:55Q3K!sl'2!s,%3!t;5!#?M%_O3S55!xY+56O4S5!#W514x!xY%58!t^'!#jW,4~!#jW659O4S5:O2S5;!#8$OlO1S5<!t}5=!v%U!s;$!{R/!s|5>!w'@!y>$5?O1S5@O1S5A!sTA}O1S5BO1S5CO1S5D!sT>!}W2!s8$!#[w75!#@G$!wh/FO4S5G!wh15=!wh&H!wh65D!wh8IO4S5JO2S5K!}kL!w`7L!w`I6Q!zD7M!vC:4FO1S5NO2O1S5O!sG'z!t9H4qO1S5P!t71Q!~LL!u%/!s2%3!zS$R!so%SO1S5TO1S5!#<'45V!|c-W!wy,XO4S5Y!wy2L!wy&Z!#O/$5[O2S5\!#H%R6Q4>O1S5]O1S5^O1S5_!te5`!uoI!xT+!w<$a!sn3O1S5!#=w-!w^E!#5L-!v}8!$155!t:,c!{a%!vf-dO4S5e!vf2`!vf&f!vf&gO2S5h!{9M!vN6i!#3sM!vF9j!vF-!#=C+!#`B:6!v:7!s/-2!$8Z5!t:,k!vF4lO4S5!#oF15i!vF&n!vF&oO2S5p!#7CN!yv%q!tP5r!|gO!t$-!#:F&!sl%s!t#5t!veS!#3o$!#<7/u!v=4vO4S5!#o215r!v=&x!v=&yO2S5z!y]M!v56{!y]I6Q!uq7!$-N:!#:-$}!sD;BO1S5~!#9q@5!u97!s/'!#@#4!td-60!vk361O4S62!vk2{!vk%6!#XW'!#:,-!#>o764O4S65O2S66!#HKQ5]O1S67O1S68!u$5!$/9I!sy'5S!uo9:!vq;hO1S6!$/Y:4|O1S6<!#9r@!yY+!#:Q06=!w24>O4S6?!w216!$-T%6@!w266<!w28AO4S6BO2S6C!{GL!vz7D!~VI6Q!#;r56!#Z1-!#SU5!$BQL!t6/R!t63!t>,F!t>%_O3S6G!vr,HO4S6!#Z716D!vr&!#Z7%6KO2S6L!#6&N!zN%!$D93S6N!uNL6Q5TO1S6!#uW3S6!$1R-!#ZG42DQ!uX/QO4S6R!uX2N!uX&S!uX&TO2S6U!x|M!uP6V!x|K!uH7W!uH-!#`/42R!uH0XO4S6!#B-16!#XZ%6Z!uH&[O2S6\!#B'O!s8$4!#t-5!tt']!uYK16!t'916Q1x!t-;!t8/^!#3:@!s%-5@!sb3_!sbMC!sb3`!sb;6!s%45Q!#Ym56a!sgA!tQ2!$P746b!}^+!x_,cO4S6d!x_2]!x_&e!t<'!#5O-`!#5O7fO4S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2Q10Q1aQ1lg00XYS77p,1Vp!$KP$9>S78Q1?Q1`p,2HMg00ZQg00ACS79g00ZkS7:O2S7;g00LcS7<Q!s>$[KS7=g004;S7>Q!s%&9f0g00VYS7?Q!s%-g00[gS7@g00\ES7Af1Q1?O2Q7AQ1bQ1?g00\bS7Bg00]BS7CQ1!#uy$2S7Df0O2O2!sq+i201fi211ai221wi231vi241ni251ci263lo'i273hi'n011200009301211221232!s1%4!s9=412521126127!sA'!s-3pB0120Q78O3Q7:O3dQ10g00^nS7EQ11Q!s+J7EO2S7FO2S7GO2S7HO2S7IO2S7JO2S7KO2g00_JS7LQ10!sW$KQ!s2,J!s2-I!s2-H!s2-G!s2-F!s2-EQ7LQ7LO4S7MO4!s$/S7Ng00_fS7O!wN$eQ7;Q!xd'aPS7PQ13!w{%c>S7Q!ws%!u}+^g00dkS7RO1g00;iS7SQ!s3&eWS7Tg000OS7U!s8$f5S7VQ!s3'SS7Wg00g7S7X!s;'gbS7Yg00hAS7ZQ7Zg00haS7[g00iAS7\Q7Ug00ilS7]Q7UQ1YO2S7^g00jOS7_Q!s<&?O2S7`O4g00k6S7aO7g00kVQ!t6&Q7[O2S7bg00l8f0f2!ui/ljf0f!zA$:O3dg00mV!t8%f1O3O4S7ci284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:g00V=S7dQ1Y!th$f0i2;7__arith!sI$;g013H!#6X&!$L@$7eQ2AO2S7fg0140S7gQ1YQ7eO2Q!sq%2AO2Q!s<$g00o;Q!sW+hO2pB1000!s+%S7i!sX&7eO2S7jQ7Eg014L!sX%f1O3pB0000i2<2Ha!{P$<S7kQ!sP$!sa'!s{/!sF$lQ1^!xW$Q!x_&Q7T!v{&!xP%Q7W!w6,YQ!x<$Q7[Q!x2'n5S7mQ7UQ7`!w}&!u5%nO3Q7_g00nX!sD$!sA$!un$1JO3S7oO4Q7aO7Q7bQ7c!wJ%!w>%!w5%!u$$bQ1?!v@&hO2f0!w,%i2=6__sat!s6%=i2>!s6%1!s6$>Q7dQ7D!sY$eO;Q1af0i2?1H!sD$?Q!#6F+Q78Q1dQ1kp,2HM!yT+Q7=Q!#5s/Q!#5n0Q7@Q!#5d$d!#5d+dQ7BQ7CQ1k!#5Z&p!#5Z1!#5-~!#5-37MQ7O!t[$!~g,Q!~b&dQ7Q!tv%!~],!xr]Q7^Q7_Q!xs21cO2S7qO3S7r!xXGY!vk$!xP'Q7fQ7iQ7kQ!z_b!te'r!te'4!}O%2S7s!z_$Q!zGLd!sc,!zL0!zB%!z8-p!z8,l!sK&?O4Q10Q28Q76!s/$4Q27!zG3nQ23!zG[n!zG,n!zG&23!zG't!zG~!zGENQ7O!t[$!zG5nQ7Q!tv%!zGo!xW%nO2S7u!z9Jn!z9~uQ!#5b%!z%Mn!#5J4!y|4t!y|+24!y|'!yh225Q26!yhZ25!yh+25!yh'6!#:q$vO2S7w!#54~!#54H26O1eS7x!yn325!yn$6O1S7y!#5:uuQ!#5/$z!ytI25!yt~zQ!#4wR25!#4wJw!yy,7!#4w1JQ75!s/$FQ2I!z539Q2E!z5[9!z5,9!z5'E!#4w&{!#4w~!#4wIE!#4w529!z/$E!#4wv29O2S7|!z%J9!z%~|!#4wS29!#4wE{!y|,F!#4w:GQ2H!yh[G!yh,G!yh'H!#4w$}O2S7~!#4w~!#4wIHO1eS80!yn4G!yn$HO1S8!#C3v|!#4w$82!ytJG!yt}82!#4wTG!#4wJ~!yy,I!#4w1WQ7!s/%TQ2V!z53MQ2S!z5[M!z5,M!z5'!#mb$2S83!#4w~!#4wIS!#4w6M!z/$S!#4wwMO2S84!z%JM!z%~4!#4wTM!#4wD83!y|,T!#4w:U!#4w]U!yh,UQ7}O2S85!y^~!y^D!#4^5UQ!#4Vv84!#4V%6!ySJU!yS~6!#4VTU!#4VI85!yX,V!#4V1eQ73!s/$bQ2d!yl3XQ2a!yl[X!yl,X!#4V&a!#4V&7!#4V~!#4VIa!#4V6XQ7Q!tv%!#4VtXO2S88!z%JX!z%~8!#4VTX!#4VE7!y|,b!#4V:c!#4V]c!yh,c!#4V%9!#4V~!#4VUc!#4Vx8!#4V%:!ySJc!yS~:!#4VTc!#4VJ9!yX,d!#4V1pQ72!s/$mQ2o!yl3gQ2l!yl[g!yl,g!#4V&l!#4V&;!#4V~!#4VIl!#4V6gQ7Q!tv%!#4VtgO2S8<!z%Jg!z%~<!#4VTg!#4VE;!y|,m!#4V:n!#4V]!#db+2n!#4V%=!#4V~!#4VUn!#4Vx<!#4V%>!ySJ!#dM}8>!#4VTn!#4VJ=!yX,o!#4V1zQ71!s/$wQ2y!yl3qQ2v!yl[q!yl,q!#4V&v!#4V&?!#4V~!#4VIv!#4V6qQ7Q!tv%!#4VtqO2S8@!z%Jq!z%~@!#4VTq!#4VE?!y|,w!#4V:x!#4V]x!yh,x!#4V%A!#4V~!#4VUx!#4Vx@!#4V%B!ySJx!yS~B!#4VTx!#4VJA!yX,y!#4V03:Q70!s/$7Q39!yl3~Q3!#r>[~!yl,~!#4V%36!#4V&C!#4V~!#4VH36!#4V6~Q7Q!tv%!#4Vt~O2S8D!z%J~!z%~D!#4VT~!#4VEC!y|+37!#4V938!#4V\38!yh+38!#4V%E!#4V~!#4VT38!#4VxD!#4V%F!ySI38!yS~F!#4VS38!#4VJE!yX,9!#4V1FQ6~!s/$CQ3E!yl3;Q3B!yl[;!yl,;!#4V&B!#4V&G!#4V~!#4VIB!#4V53;Q7Q!tv%!#4Vs3;O2S8H!z%J;!z%~H!#4VS3;!#4VEG!y|,C!#4V:D!#4V]D!yh,D!#4V%I!#4V~!#4VUD!#4VxH!#4V%J!ySJD!yS~J!#4VTD!#4VJI!yX,E!#4V1RQ6}!s/$OQ3Q!yl3HQ3N!yl[H!yl,H!#4V&N!#4V&K!#4V~!#4VIN!#4V6HQ7Q!tv%!#4VtHO2S8L!z%JH!z%~L!#4VTH!#4VEK!y|,O!#4V:P!$<0\3P!yh,PQ7vO2S8M!y^~!y^E!$;o33PQ!$;gv8L!#4V%N!ySJP!yS~N!#4VTP!#4VJM!yX,Q!#4V1[Q6|!s/$XQ3Z!yl3SQ3W!yl[S!yl,S!#4V&W!#4V&O!#4V~!#4VIW!#4V6SQ7Q!tv%!#4VtSO2S8P!z%JS!z%~P!#4VTS!#4VEO!y|,X!#4V:Y!#B-]Y!yh,Y!#B-%Q!#B-~!#B-UY!#B-xP!#4V%R!ySJY!yS~R!#4VTY!#4VJQ!yX,Z!#4V1iQ6{!s/$fQ3h!yl3^Q3e!yl[^!yl,^!#4V&e!#4V&S!#4V~!#4VIe!#4V6^Q7Q!tv%!#4Vt^O2S8T!z%J^!z%~T!#4VT^!#4VES!y|,f!#4V:g!#4V]!$#$+3g!#4V%U!#4V~!#4VUg!#4VxT!#4V%V!ySJ!#~k~V!#4VTg!#4VJU!yX,h!#4V1sQ6z!s/$pQ3r!yl3jQ3o!yl[j!yl,j!#4V&o!#4V&W!#4V~!#4VIo!#4V6jQ7Q!tv%!#4VtjO2S8X!z%Jj!z%~X!#4VTj!#4VEW!y|,p!#4V:q!#O^]!$#$+3q!#O^%Y!#O^~!#O^Uq!#O^xX!#4V%Z!ySJ!#~k~Z!#4VTq!#4VJY!yX,r!#4V042Q6yQ10Q3~Q41!yl3uQ3}!yl[u!yl,u!#4V&}!#4V&[!#4V~!#4VI}!#4V6uQ7Q!tv%!#4VtuO2S8\!z%Ju!z%~\!#4VTu!#4VE[!y|,~!#4V940!#B-\40!yh+40!#B-%]!#B-~!#B-T40!#B-x\!#4V%^!ySI40!yS~^!#4VS40!#4VJ]!yX+41!#4V1<Q6x!s/$9Q4;!yl33Q48!yl[3!yl,3!#4V%48!#4V&_!#4V~!#4VH48!#4V543Q7Q!tv%!#4Vs43O2S8`!z%J3!z%~`!#4VS43!#4VE_!y|,9!#4V::!#4V]:!yh,:!#4V%a!#4V~!#4VU:!#4Vx`!#4V%b!ySJ:!yS~b!#4VT:!#4VJa!yX,;!#4V1LQ6w!s/$IQ4K!yl3BQ4!yl\B!yl,B!#4V&H!#4V&c!#4V~!#4VIH!#4V6BQ7Q!tv%!#4VtBO2S8d!z%JB!z%~d!#4VTB!#4VEc!y|,I!#4V:J!#4V]J!yh,J!#4V%e!#4V~!#4VUJ!#4Vxd!#4V%f!ySJJ!yS~f!#4VTJ!#4VJe!yX,K!#4V1TQ6v!s/$QQ4S!yl3MQ4P!yl[!%#-+4!%#-&4P!#4V&g!#4V~!#4VIP!#4V6MQ7Q!tv%!#4VtMO2S8h!z%J!%#-~h!#4VT!%#-Fg!y|,Q!#4V:R!#4V]R!yh,R!#4V%i!#4V~!#4VUR!#4Vxh!#4V%j!ySJR!yS~j!#4VTR!#4VJi!yX,S!#4V1`Q6u!s/$]Q4_!yl3VQ4\!yl[V!yl,V!#4V&\!#4V&k!#4V~!#4VI\!#4V6VQ7Q!tv%!#4VtVO2S8l!z%JV!z%~l!#4VTV!#4VEk!y|,]!#4V:^!#4V]!$#$+4^!#4V%m!#4V~!#4VU^!#4Vxl!#4V%n!ySJ!#~k~n!#4VT^!#4VJm!yX,_!#4V1kQ6t!s/$hQ4j!yl3aQ4g!yl[a!yl,a!#4V&g!#4V&o!#4V~!#4VIg!#4V6aQ7Q!tv%!#4VtaO2S8p!z%Ja!z%~p!#4VTa!#4VEo!y|,h!#4V:i!#4V]i!yh,i!#4V%q!#4V~!#4VUi!#4Vxp!#4V%!%khI4i!yS~r!#4VTi!#4VJq!yX,j!#4V1wQ6s!s/$tQ4v!yl3nQ4s!yl[!%,t+4!%kX&4s!#4V&s!#4V~!#4VIs!#4V6nQ7Q!tv%!#4VtnO2S8t!z%J!%-1~t!#4VT!%kXE8s!y|,t!#4V:u!#4V]!$#$+4u!#4V%u!#4V~!#4VUu!#4Vxt!#4V%v!ySJ!#~k~v!#4VTu!#4VJu!yX,v!#4V05;Q6r!s/$7Q5:!yl3xQ5!$4\Z4!%,t+4x!#4V%5!%#-'w!#4V~!#4VH5!%#-64xQ7Q!tv%!#4VtxO2S8x!z%J!%-1~x!#4VTx!#4VE!%r5+5!%#-:58Q59!yhZ5!%#-+58!yh'9!yh'y!yh~!yhEM!yh$9!yh658!yh$9O!#4nvx!#4n%!%y#I5!%#F~!%y#T5!%#FKy!yp,:!#4n1KQ6q!s/$GQ5J!z+3=Q5F!z+[=!z+,=!z+'F!z+'!%y#~!%y#I5F!z+7=!z+$F!#4nv5=O2S8!%y#I5=!z%~!%y#T5=!#4nE!%y#+5G!#4n:HQ5I!yh[!$xX+5!$xX&5I!yh'}!#4n~!#4nII!yh7H!yh$I!#4nw!%xv&~!ykJ!$x[~~!#4nTH!#4nJ}!yp,J!#4n1\Q6p!s/$YQ5[!z+3LQ5X!z+[L!z+,L!z+'X!z+&90!#4n~!#4nIX!z+7L!z+$X!#4nwLO2S91!z%JL!z%}91!#4nTL!#4nD90!y|,Y!#4n:Z!$V~\5Z!yh,Z!$V~$92!y^~!y^E!$V~35Z!$V~w91!#4V$93!ySJZ!yS~3!#4VTZ!#4VI92!yX,[!#4V1hQ6o!s/$eQ5g!yl3`Q5d!yl[`!yl,`!#4V&d!#4V&4!#4V~!#4VId!#4V6`Q7Q!tv%!#4Vt`O2S95!z%J`!z%~5!#4VT`!#4VE4!y|,e!#4V:f!#4V]f!yh,f!#4V%6!#4V~!#4VUf!#4Vx5!#4V%7!ySJf!yS~7!#4VTf!#4VJ6!yX,g!#4V1pQ6n!s/$mQ5!%xv25iQ5!%xvZ5!#r++5i!#4V&!%xv&98!#4V~!#4VI!%xv65iQ7Q!tv%!#4VtiO2S99!z%J!#rA}99!#4VTi!#4VE8!y|,!%xv:5n!#4V]!#r$+5n!#4V%:!#4V~!#4VUn!#4Vx9!#4V%;!ySJ!#qk}9;!#4VT!%xvJ9:!yX,!%xv15zQ6m!s/$wQ5!%xv25rQ5!%xvZ5r!yl,r!#4V&!%xv&9<!#4V~!#4VI!%xv65rQ7Q!tv%!#4VtrO2S9=!z%Jr!z%~=!#4VTr!#4VE<!y|,!%xv:5x!#4V]!#r$+5x!#4V%>!#4V~!#4VUx!#4Vx=!#4V%?!ySJ!#qk}9?!#4VT!%xvJ9>!yX,!%xv166Q6l!s/$2Q65!yl3{Q61!yl[{!yl,{!#4V%61!#4V&@!#4V~!#4VH61!#4V6{Q7Q!tv%!#4Vt{O2S9A!z%J{!z%~A!#4VT{!#4VE@!y|+62!#4V963Q64!yhZ6!$xp+6!$xp&64!yh'B!#j~~!#j~H64!yh663!yh$4!#j~v9A!#4n%C!ykI6!$xs}9C!#4nS63!#4nJB!yp,5!#4n1CQ6k!s/$?Q6B!z+39Q6>!z+[!&ro+6!&ro&6>!z+'D!#4n~!#4nI>!z+79!z+$>!#4nv69O2S9E!z%J!&ro}9E!#4nS6!&roE9!'6x+6?!#4n:@Q6A!yh[@!yh,@!yh'A!yh'F!#4n~!#4nIA!yh7@!yh$A!#4nwE!#4n%G!ykJ@!yk~G!#4nT@!#4nJF!yp,B!#4n1LQ6j!s/$IQ6!%$626DQ6!$C<Z6!&$<+6D!z+'!%$6&9H!#4n~!#4nI!%$666D!z+$!%$6w6DO2S9I!z%J!&$Q}9I!#4nTD!#4nEH!y|,!%$6:6!%$6]6!%$6+6!%$6%9J!y^~!y^D!$I~46!%$6x9I!#4V%K!ySJ!%$6}9K!#4VT!%$6J9J!yX,!%$616UQ6i!s/$RQ6T!yl3NQ6Q!yl[N!yl,N!#4V&Q!#4V&L!#4V~!#4VIQ!#4V6NQ7Q!tv%!#4VtNO2S9M!z%JN!z%~M!#4VTN!#4VEL!y|,R!#4V:S!#4V]!&$8+6S!#4V%N!#4V~!#4VUS!#4VxM!#4V%O!ySJ!&#{}9O!#4VTS!#4VJN!yX,T!#4V1\Q6h!s/$YQ6!$;v26VQ6!$;vZ6!%$6+6!%$6&6!$;v'P!#4V~!#4VI!$;v66VQ7Q!tv%!#4VtVO2S9Q!z%J!%$6}9Q!#4VT!%$6E9P!y|,!$;v:6Z!#4V]!$;v+6Z!#4V%R!#4V~!#4VUZ!#4VxQ!#4V%S!ySJ!$;v~S!#4VT!$;vKR!yX,!$;v16dQ6!$;m26]Q6c!yc[]!yc,]!#4M&c!#4M&T!#4M~!#4MIc!#4M6]Q7Q!tv%!#4Mt]O2S9U!yxJ]!yx~U!#4MT]!#4MET!ys,d!#4M:eQ6f!yh[e!yh,e!yh'f!yh'V!#]E~!#]EIf!yh7e!yh$f!#]EwU!#4e%W!ykJe!yk~W!#4eTe!#4eJV!yp,!$<,,!s$aQ11g0150S9X!z\$1?Q1OQ1PQ1QQ1VQ1Xg016aQ7h!ts,S9YO8Q11Q!sY'nQ1sQ1vQ1yQ1|Q21Q!sG229Q2;Q2?Q2AQ2C!sG7MQ2NQ2P!sG$Q!sG7XQ2[Q2^!sG$`!sG7gQ2hQ2i!sG$k!sG7qQ2s!sh'u!sG7~Q32Q33Q2AQ35!sG63;Q3?Q3@!sG$A!sG7HQ3IQ3LQ1yQ3M!sG7SQ3T!ts&3V!sG7^Q3aQ3b!sG$d!sG7jQ3kQ3m!t1$n!sG7uQ3wQ3y!sh$!wR743Q44Q45Q2AQ47!sG7BQ4E!sh&4G!sG7MQ4N!sh'O!sG7VQ4XQ4Y!sG$[!sG7aQ4bQ4d!sG$f!sG7nQ4o!yG&4r!sG7xQ4yQ4{Q4~Q51Q54!sG35=Q5>Q5AQ5DQ5E!sG7LQ5MQ5NQ1yQ5QQ5V!sG4`Q5b!sG'c!sG7iQ5jQ2A!sG$k!sG7rQ5t!sG'u!sG7{Q5|Q5}Q5~Q60!sG669Q6:Q6;Q6<Q6=!sG7DQ6E!w1&1VQ6F!sG4NQ6P!ws&2C!sG7VQ6W!x]&2Q!sG+!sD']Q6^Q6_Q6`Q6aQ6b!sD$O2!s$_eo").
Qed.

  (* [comment removed for export] *)
  Lemma astat_cells :
       rw_cells bsegs m 0x65cc50 [C4 (Z_to_bv 64 (V 44%nat))]
    /\ rw_cells bsegs m 0x67cf68 [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells bsegs m 0x67cf88 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
    /\ rw_cells bsegs m 0x16b9e0 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0xd64d0 [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells bsegs m 0xd3070 [C8 dso])
    /\ rw_cells bsegs m 0x67d3f0 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xd5c20 [C8 (Z_to_bv 64 0xd5b38)]
    /\ rw_cells bsegs m 0xd5b38 stdin_cells
    /\ rw_cells bsegs m 0xd5b30 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs m 0xd5a40 [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells bsegs m 0xd7350 [C4 (Z_to_bv 64 1)]
    /\ rw_cells bsegs m 0xd6480 [C8 (Z_to_bv 64 1)]
    /\ rw_cells bsegs m 0xd73f0 [C8 (Z_to_bv 64 0)].
  Proof.
    repeat match goal with |- _ /\ _ => split end.
    - mf V m HM (MCell (ZLit 6671440) 4 (ZV 44)) H. exact H.
    - aimg V m HM 0x67cf68 [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6803336) 1 (ZLit 1)) H. aimg V m HM 0x67cf89 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
      exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
      apply (proj2 (rw_cells_app bsegs m 0x67cf88 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
    - aimg V m HM 0x16b9e0 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0xd64d0 [C1 (Z_to_bv 8 0)] H. exact H.
    - exists (Z_to_bv 64 0xd3070). aimg V m HM 0xd3070 [C8 (Z_to_bv 64 0xd3070)] H. exact H.
    - aimg V m HM 0x67d3f0 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0xd5c20 [C8 (Z_to_bv 64 0xd5b38)] H. exact H.
    - unfold stdin_cells. aimg V m HM 0xd5b38 [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 0xc2ff4); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 0xc3020); C8 z64; C8 (Z_to_bv 64 0xc3138); C8 (Z_to_bv 64 0x67d810); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)] H. exact H.
    - aimg V m HM 0xd5b30 [C8 (Z_to_bv 64 RSTDOUT)] H. exact H.
    - aimg V m HM 0xd5a40 [C8 (Z_to_bv 64 RSTDERR)] H. exact H.
    - mf V m HM (MCell (ZLit 881488) 8 (ZLit 72340168526266369)) H. eapply (rw_C8_C4 _ _ _ _ (Z_to_bv 64 0x01010100)); [exact H| apply bytes_eq_of_unsigned; vm_compute; reflexivity].
    - mf V m HM (MCell (ZLit 877696) 8 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 881648) 8 (ZLit 0)) H. exact H.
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
    exists (repeat (Z_to_bv 8 0) (Z.to_nat 262144)). apply (img_zero_chunk V m HM 0x60c1c0 262144); [vm_compute; reflexivity| apply rwz_fast; [lia | lia | lia | vm_cast_no_check (eq_refl true)]| lia| lia| lia].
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
    replace (shad 0x67d400) with 2148301440 by reflexivity. replace (shad 0x67d840) with 2148301576 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148301441 2148301569 (fun _ => 0)); try reflexivity; try lia.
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
    replace (shad 0x5fc180) with 2148235312 by reflexivity. replace (shad 0x60c1c0) with 2148243512 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148235312 2148243512 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero4 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma astg_init : ASTG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "##nDp%1p%2p%3p'2g00;5g00;iS10g000mS11g001PS12g001nS13Q!s%$g002SS14O1O1O1S15O1S16O1S17O1S18Q18g00<dS19g007VS1:p,1mg017>S1;g00NES1<g00NeS1=g00PMS1>g0190S1?f0O2g00S3S1@Q1=O1O3O4i202sjpB0120g00W_S1AQ17g00W9S1BQ16g00EZS1CO2S1DQ1?O3S1Eg01:fQ1?g01;ES1Fg00>MS1GQ!uB'!s%C5!u['H!s/%!s$3S1IO1S1Jg01;eS1Kg000OS1LQ1IQ1Lg00LcS1MQ1Lf0g00\bS1NQ1JO1S1OO3i211z!uJ$1Q1KQ!s\'Q!sW$Q1If0O3!sE%g00ZQS1P!s>%O2S1QQ1Og01<CS1R!s]$@g00dkS1SO1Q10Q1SO1g00eWS1TQ1L!s3$f5S1U!s3+SS1Vg00g7S1W!s;'gbS1Xg00hAS1YQ1Yg00haS1Zg00iAS1[!uJ%ilS1\!tY$!w4$]g00jOS1^Q!s<&!to$_O4g00k6S1`O7g00kVQ!t6&Q1ZO2S1ag00l8f0f2Q1Pg00ACS1bg00ZkS1cO2S1d!v#$bg00ljf0f2O2Q1cO3dg00mV!tM%f!y3$S1ei224__ffpB2122i238__varmap!s8$3i245__wit!s5$4g00V=S1fQ1C!t}$f0i257__arith!sI$5S1gO2O6Q1NQ1?O1g01<aO6O3Q1Mg0000S1hQ1?Q1JO3S1i!x-$hQ1J!s+$9Q!{Y%Q!z$1g00>kS1j!s7'jQ!s2,3!s;1!s%23Q!|}'!s$?S1k!s51lQ1<Q1=Q1>f0Q!|?$Q1Df0O3O2Q!|k061n!z#$6!u>1MQ1hf0!uZ$!sE'P!sE%!}Y$T2!sx$!s~&!v%&mO2S1ng01>Y!s>0oO6!sw%Q1n!s9&pQ1pg01?;S1q!x>$0!ta$p-0i272cspB1127S1r!{x%!wK$@6S1s!sP-!sA$!s4%O1S1tg01@]p-0!s%%g01A;S1uO4S1vO4S1w!wc,O2Q1qQ11Q12Q1HO1S1xO1S1yg0038Q!#4z$zpB1!xZ${!tn$r!s5'|!tE${O1S1}Q1s!sC%!tt'Q1wO4S1~!t9%O1!t5$!tY$YS20O1Q1{Q1|!sq&21!u8&20!u8$22!sv${Q1|Q1}Q1~O4S23Q19g01BXS24!sR'Q21!si'5!sY$!s=+Q22Q23O4S26g01CES27Q25Q!s4$D;S28!sR03Q28!t>'~!s2$!uB%w!s2$!w--vg01E2!s1$ug01EcO3O4!s$&3Q19O4Q1:g01FTS29!t1+1:O2O8!{s$29Q1{!w@%O8Q1l!s7$LQ1lO2!zf+!z8$mO2S2:!z`,!sD-n!sD&;!sD-24!sD$!ty%!s-'i281l!yW$8S2<i291a!s4$9S2=!vM$=Q2<!wA$!s[$s!sf3Q1tQ1tO4S2>O4S2?Q27Q2=Q2?!v5$!sc$2>!vA-!s^-g01G@S2@!zV,!vB'<!sI%2:Q2;!u,$hQ18Q1=i2:2b!{U%:S2A!s/$6S2B!tf$hQ2A!|H%!tw&!tN$1MQ18O1!u8'O4S2CO4S2D!tw$BQ2D!tk$!sc$2C!s2$!s^+!tR$!v]&!th&!w?%ng01Go!~Y+!}#$HZ!tH&nQ1Jf0O6Q1mQ!x<&8!wT$O!wq+!s-+!xo%!s9/O2O:O;i2;5lemmapB012;f0g01II!#6+'l!t&$yg00<IS2EQ1fQ1lg00M[S2FQ1xf0O2S2GO2g0140S2HQ2Gg00E=S2I!sd$NQ1n!t:$2!sJ$K<S2J!#3y&hQ!sx'Q!ss%2O2S2KO2S2LQ2HQ2KQ!sl'f0O1O2S2MO2O2!#5P$f0!v@$oO6!sm3!sP$NO2!sj$N!sj'OO2S2OO2O2Q2J!{M$OQ1L!sb33O2S2P!sb&P!sb%!u[%Q!tI+1f0Q1IQ1RQ1Ig01KXS2RQ2EQ!u+,!t:$SO2!s<1I!vZ$1L?S2T!#;-&S2U!v;%S2Vg01L\!sV$S!s\2Q1Lf0i2<1x!tO$<!u/$TQ1Cf0!tb&<S2WQ1IO1S2XO1S2YO2S2Z!w:$M!tR%LQ1Pp-0Q2LO2Q1M!s1%Q2LO3eO3g01MkS2[!v6$!tI$1Lf0!t;&!s4$Q1Lg01NPQ2Hf1f0O2O1i2=1y!sJ$=!sP'KQ2KQ!#AL$2KO2Q2OQ2Zg01Nn!t$&!s%/2I!t4/!s19!sJ$!s%$P!tP%OT!t[+P7Q2I!t[&4O2i2>1m!s]$>!#;b&l!s%$!#C'$lO2Q1OQ2Yg01P[S2\!zE$!t]+N!s%$!t]9h!sj'!zF&!s>'JQ2XQ2!#BA$!sr+F!sa0NQ2Wg01Q@!yH$IQ1QO<S2]O<OBO<O6f0O4Q2VQ2RQ1i!#E=&!#@n$Q2UO3S2^Q2[!t+'!#3y&N!#:w+hQ1hg01Qm!sc+f1!sI$!tx$3!sZ%!vB$3g01RJ!vM&3!w}01?!tC+!u_'!s4$O2!uZ']O<S2_f5O4S2`Q2^g01RmS2a!s[&!#C=$!s['S2bg01SR!{J,cg01T4!{t$H!s<'!u#&2UQ1IO3!|:%1f!vB$C!sD0CO3!|/%d!s5$LQ1gi2?2z0pB212?i2@2H!s2%@i2A4cstr!s4$AS2ei2B2E!sC%Bi2C3Ha!s3%CO2!#3>$!|v3!t}$f!#3+'yQ1BQ1xQ!~q$1y!td$zp,1mf0O1g01TNS2gQ17O1!vq&9g01U0!#6>$V!#M{$09>S2h!#EP&j!s+-!#DK02iQ!#Lv8j!#Eo?!s;54!su%jO1S2!t10!s$?S2lp,2HMQ!#I\,[Kg004;S2mQ!s%%1bf0g00VYS2nQ!s%-g00[gg00\ES2of1Q2iO2Q2oQ2l!z+$2!sO+i2D1fi2E1wi2F1vi2G1ci2H3lo'i2I3hi'n0112D00093012912E12F2!s1%6!s9=612G2112H12I!sA'!s-3!wg$DQ2hO3!#K~$Q2PQ!{5$Q!{0'2bQ2cQ!z$,LQ1@Q!#O$01V`Q1Lf!|'$!#Nz&1W>!#Mb+XQ1Y!s%$Zg01WbS2p!sB7Q1V!s=9!#7&$!#3[$lO2S2qQ1^g01XF!s9$4O2S2rO4Q1`O7!skA2rg01XiS2sg00n5!s9$qQ1_O3S2t!sh&O7Q2gQ1YO1Q!tv]!x]$1^Q!tfLQ2s!sa'lO2!tY+O8Q1aQ1e!#PB$!#P6$!#P,$i2J4__x1!x1$JQ!#=N,f0O2Q2Hf0Q!}m'!s?$2i!wh$2Hf1!t2%2!#Hj$pB112Jf0!#>,%8O2f5O!t9%5!#3V$!#3P$!#3H$!#3?$O:f3g01YPf3O1O6i2K2Ha!sA$K!s+'0!s+'9g01[F!#3Q$!#7|%2^Q2_f1O4S2u!z&?!z#1Q!#U|%!y{'!yFH!#Y=I!#3?-jQ2jO!~~Hv!xS&q!xS+!wr9!wE$v!z{$f0!vxAQ!v0&!sl%BS2wQ!vB}2tQ!#X`+!vHP!s%1!#6RNx!{D+!vL@fQ2x!vLF!#7A+1]Dg01_0g01`aO1g00R5S2yQ!s%~!s%~!s%%g00RT!vsE!s$~1O1g01b2S2zg016aQ1lQ2vO2O1Q2zQ1IO1O4!#90$O6!zg~1]!|vL1C!|vI!#\3/fQ2Mg00o;!{m'!#>o%{!s6$HO1S2|O2S2}!#N%&!#d:0fQ2QQ!sC+1!v#@g013HQ2{Q2|!#Mj$1CQ2{O2!u2&!s</}!#7I,000!sH'{O2S2~g00^nS30g014L!sv%f!#BQ$!sW$012KQ2~Q3!s]+!st/12K!#3@eg00nX!#;:,!u<$xO3!~>J}!wl,i2L6__sat1!s6$Li2M!s6%!s_%M!x4=O!#Q'$Q2w!#d8$nQ1oO6O8O2i2N1H!sM$NQ1?f0O6i2O1E!s8$O!#d--;!#ZZ,?Q1E!#bW0eO4o").
Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1_init : atx_cells1 m.
  Proof.
    clear HAT. unfold atx_cells1, AATX, AATX_CALL, ACOV_HOOK.
    repeat match goal with |- context [(6802760 + ?b)%Z] => let v := eval vm_compute in (6802760 + b)%Z in change (6802760 + b)%Z with v end.
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - aimg V m HM 0x67cd48 [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0x67cd4c [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6802768) 4 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 6802776) 8 (ZLit 6802784)) H. exact H.
    - aimg V m HM 0x67cd60 [C8 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6802792) 8 (ZLit 777180)) H. exact H.
    - mf V m HM (MCell (ZLit 6803048) 8 (ZLit 507656)) H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma atx_cells1w_init : atx_cells1w m.
  Proof.
    clear HAT. split; [exact atx_cells1_init|]. unfold AATX. split.
    - aimg V m HM 0x67cd70 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM 0x67ce70 [C8 (Z_to_bv 64 0)] H. exact H.
  Qed.

  (* [comment removed for export] *)
  Lemma aincb_init : rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. unfold AAEF_INCB. aimg V m HM 0x60c194 [C1 (Z_to_bv 8 0)] H. exact H. Qed.
  Lemma alibc_init : exists cdt thr sec tm1, rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
  Proof.
    clear HAT. unfold ALIBC.
    mf V m HM (MCell (ZLit 6803336) 1 (ZLit 1)) H. aimg V m HM 0x67cf89 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
    exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
    apply (proj2 (rw_cells_app bsegs m 0x67cf88 [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
  Qed.

  (* [comment removed for export] *)
  Lemma atrun_cells0_init' : rw_cells bsegs m 0x60c190 [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. aimg V m HM 0x60c190 [C1 (Z_to_bv 8 0)] H. exact H. Qed.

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
    ltac2:(KReplay.run1z (kr_t_AD_handoff0 ()) [] "#&wFp%1p%2p%3p%4p%5p%6p%7p'2p'3g000OS10Q!s%'g00V=S11g01bcS12p,2rcO1f1O2Q11f2f4O2g0140S13f5f4!s=%5f3!s/$g00E=S14f6g00>MS15g001nS16Q!s%$g002SS17O1O1S18O1S19O1S1:!s{$dLS1;!sw&Q1;O2g00LcS1<!tf$12hS1=f7Q15Q!sv'Q!se%>!sv%?O1S1@!s]$EZS1AO3S1BQ1Bg01f4S1Cp,1Vg01goS1Dg01igS1Eg00RTS1F!s|1!s%Hg00>kS1GQ!s%N!up&HO1S1IO1!s$%S1J!s,%K!s8'O1S1LO1S1M!s8,!s$7S1NO1O1!u3$G!s%R!t%4S1O!t05O3S1Pp,2HPg00ZQS1Qg00ACS1Rg00ZkS1SO2S1TQ1<Q!s9$[KS1Ug01kTS!w3$mAS1WQ1PO1Q1DO3Q1SO3dO5g01o;S1Xp,1VQ1PO2Q!we%Q1DQ!w[%5S1YQ!s%3F!tv%ZO1S1[O1S1\O1S1]O1S1^Q1A!u~$JO1S1_O3S1`!u-$Q!tl'Q1UQ1VQ1WQ1`!t]2Q!tX'`!tX2!tM1^O1S1aO1S1b!tW%c!tC'H!vH%d!t@<d!t@;dO2g020iS1eg007VS1fp,1Vp,1mg009>S1gg022Yg024FS1hQ1hg0262S1ig027^S1j!zz:?!xE'k!s/'lO1S1mO1g029JS1n!vo%2Q1iQ!sl&kO1S1oO1Q1nQ1cO1S1pO2O2Q!t3<!s%>!z-26Q!{F/!s$ES1qO1O2S1rQ!ul$!tt%g02;6S1sQ!uC%t!ty&!u>0s!u>&uO1Q!u6^!s%2G!sJF!tb$v!u4%w!uG5xO1!s$MS1y!uv%zO2S1{p,2HM!yp/g004;S1|g02;TS1}Q1{O1Q1g!yz+7g005hS1~Q!yi,Q1{O4Q1e!s90gg02=CQ1rQ!t:$20!t:4Q1|Q1}Q20!t02Q!t'120O4g01;eS21Q10Q14g02?0S22g02@]S23Q!#9H'Q1:O2S24O2S25Q10g02A:S26!sv%mf0g016aS27!z7d!s%Dv!wSE!s$AS28f0O2S29O4i201zpB0120g02B_S2:!w+%4!v,%DWS2;Q1m!~\%!zv%2;Q1o!s7%cO1S2<!zr%qO2S2=!s`%!sJ$t!s[3uQ!sR'yO2!sO$5Q1NO1S2>Q!vy%?Q27Q28Q2?O2f1g02E4S2@!wM4Ag02EUS2B!xa$0Q1:Q1AO3S2CO1S2D!s<'!s\,!t_%:!t4$Q1=!sw4EO2O3pB1000S2Fg02EnS2G!sM4HQ13Q1A!s4&Ig00<IS2JQ11Q1AQ2EO2Q13Q2E!sG$O2!sw'Kg02FUS2L!sw4M!sw$!u4$2S2NQ2J!s7&!sr%1!sr$A!sr/Og02G<S2P!sr4QQ2C!up&24!v-$!sZ'Rg02GbS2S!sZ4T!sZ-E!sD,!sa,U!sr$!sD%0g02HHS2V!sj'!up&!#4Xa!s%+!{W;6Q1L!{<E!s$CS2W!uW-!v{$!v+-!u:kO!tWE!s$22S2XO2S2Yp-0p-!#FY+!#Fb-NES2Zg00dkS2[g02J9S2\g02JeS2]!w_%KNS2^!sW$[O2S2_Q!s?$Q!s:&ZO2S2`!s4'!#@%%2S2aO3O3S2bg02L7S2cQ!su'LcS2d!s1%MLS2e!|t%O2S2f!sl'FO2S2gO3S2h!t;1]O2S2i!sq+N5S2j!s1&!sG%s!#E0$2S2kQ2`O3S2lQ!t<$Q2fQ2aO3S2mO3O3O3g02O?S2nO2O2g00S3S2oQ2[O1O3S2pg00;iS2q!s8$g02OkS2r!sm$r!#HR$V`S2sQ10f4O2S2tf2Q!s5%6O2S2uO4S2vf1!sT%!s@&5O2S2wf3g00eWS2xQ10O1O4S2yO4S2zg00f5S2{!s=$g01W>S2|g00g7S2}!s;&0gbS2~g00hAS30Q30g00haS3!sV$bS32Q!sQ&Q2~Q!sG$Q31g00fSS33!sB:iAS34!xz%ilS35!u#$WO2S36g00jOS37g01XFS38!w$$!|D%!#I5$39O2S3:O4g00k6S3;O7S3<g02PIS3=!t?7f8O6S3>O7S3?g01TNS3@Q3!sK$|!sV7!s=;!uE9Q!u@$Q!u;%1AO2S3Ag01XiS3B!s<':O2S3CO4Q!t|%DQ!tO'!v\9Q!u>:9O6S3E!tVB!vP%!#4-$!vP&FO2S3GQ3BQ!tS-HO7O8Q!v$Xg02PmS3I!vDVCg02QQS3JQ3A!tY&O6S3K!v0,!se@:Q3Jg00n5S3L!}:%R8S3M!t%%!ur'7O2S3NO3S3OQ3GO3!t6'!udD!tJ?g02R[S3P!t9$L!s+-M!xl-5Q1wO1S3QO2S3R!wR-!~~%3SO3!sW1mO2S3TQ!{M,!sO&UO3S3V!sT35Q1>O1S3!|8$X!s\'8O2S3YO3S3ZO3!sQ-xO1S3[O2S3\O3Q3JQ3:!v$&!w3JAQ37!u\'!}Y%>O2S3]Q!v{%^!ya+_O8S3`O8O8O8g00kV!s|+3!uD$ag00l8f0f2Q!#Qc,ljf0f2O2!#FM$g00mV!u1$Af1O3O4S3bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__p!sz%:i2;4__p!sz%;!#;$:!#?/%2Wf4O2f6O2Q2IQ2Jf9Q13f7!~l&c!#A:&Q2Cg02S>S3d!#@4%3e!#@R$f7!#Cp'f3O2S3ff!xZ$g!#@^&!#@y&7!#E|+3Qf4!#Eu%mf5O2!s2%3Wf6O2S3hO2Q3[O2f7O3!#Cl%14Q2>f4O2S3i!ta'!s+8124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;S3jf0!t0%f2O2S3kQ2Xf2!#@1+!#Gr$^O1S3lQ2<!#H%'f3f1f7f8p,3HATO<i2<7__arith!xS$<i2=2H4!s2$=i2>1r!s1$>i2?1q!s1$?i2@2H3!s2$@i2A2H2!s2$Ai2B2H1!s2$Bi2C2H0!s2$Ci2D1H!s1$DQ2AQ2FQ2HQ2KQ2MQ2OQ2QQ2RQ2TQ!#Dj0Q!#De,Y!xt:ZQ2[Q2\!#?4&!#?%%Q2j!s+$kQ2_O3S3m!s=4aO3Q2h!#>p$!sf7!#?\$\O2S3nQ2`!sM%!#@z%Q2a!s/'gQ3n!sB%nO2!xx%!#?S&Q!#?K%Q2zQ!#><%!#;RR!#:bD!#3bEG!#3I'oQ!#:/^Q!#97O!#7`0CQ3UO3!#8wQ!ui]Y!#7&'>!#7/,!#?XW!#:&:RQ3N!#91+TQ3SO3S3pO3Q!#8p$!#8]Y!t75T!t70!#9o$oO2S3q!tB$!#:++qO2S3rO3S3s!#9J,]!w@$S3t!w>+!s$%Q3aQ3b!#8C$!#87$!#8-$!#7~$!#7v$!#7n$!#7f$!#7^$!#7V$!#7N$!}G:I!#OI&Af6O2Q13f6!#74%u!#74'!#6{'6!#6{+4O2S3vf7!#S\+!so,5O2S3wf8O2!#7483!#74'!sl$xO2Q!#7,4!sV$3x!#W1$!#7]%1q!#VS$2>!#7b$y!#7Df!#7;$3lQ1_O2S3z!#79-Q3lf3!#72/7f8f<!#70%;!#6}$!#6w$!#6r$!#6m$!#6g$!#6a$!#6[$!#6U$!#6P_!w{-!#4b$!#4`+!#LL,2O2S3{f1!s5&3O2S3|O4!#5%'!{6G^!|V'!#@p$8O2S3}Q3^O3S3~O3S40!zp-!s+/p!{^'q!{,$O3Q3rO3!#DJ<tO2S41Q!#D24uO2S42!sk+!s;%yO2S43O3!#4C'!{{MQ!{Z,!yq'2>f0O2S44!#\~%44O2O2S45!sF&!{P&mf!#^N'f2!zC0!#^A&!sG+u!sG'y!#9R$!zA5f0!#=n0O3!yXYO9Q!#bv'Q25!#_8&5O2S46O4eg02S[S47!#X\,1S48g02UFS49!s=1:O6!st-48!v-'8O2S4;O!zL%!~9'!vQ$<Q13f0Q4;!vP%=Q!#e3$2!wm%<g0038g000mg001PS4>!#ul$4?O1S4@O1S4A!#md$2W2S4BQ14!#Ft$O1O1g02XTQ4@g00W9Q4?!#PM$4CO2S4DO!xI%0g01K<S4!|1$48!to&3kQ13f2Q29!wC%0120f!td$!uY%!u9'1!#5=$1Q46!#>@$!|r8!|u=!s+%tf2Q!#V:'f1Q!|sTs!#:K0tQ3YO3S4FQ3s!{[%JQ4F!{OT!#8L$!u=0!#dX%!{;10!{;+1!{;+S4G!#7P,>f!xK$Hf3O2S4IQ4G!sO$4IO3!#6Z:f0f4Q24!{J/O4!{H-!#f4'4Q2=!t9&2?!t6%JQ2=!t/%JO3Q!xI%!sN2!tW$K!sN$S4LO2!uS&!yc%Q4Bf0O1O1Q!y=,f5Q4L!#F>\!#;x81!#FD4!#ES$^O2S4M!#Ep,a!#E\1g!#F43!#^O$!#_`$5!#Zn,4NO2Q2_O3!sk&!#F/'!#F,6!zN%!#]|,wf3!#8L%7O2S4OO4!zY-!#FQs!#YrHHO2S4P!#Ye/!#FY~!#FY&G!#FY,OQ4P!#FN~!#FN+S!}m+!sS@S!v,$~!v,+!t`~!#FU+!#_+8:O6S4Q!#HK}U!#HK/Y!#58$!s6%XQ3:!s6%!#HS&G!#HS3!up]!tb/^!#?P%!tp/V!#@A,Y!#@A'O3S4R!x4H4R!x4$!uk441!uk/42!t+'4!#@M+!#IT+!#IV`i2E4__x!s:%E!s+$:!s+$;!#4s?IQ2Jf8Q!#Yl+S4SQ!#Y^62O2S4Tf8!#Ia63O2S4UQ13f3!#>v&H!#S`&!sJ'7O2S4Vf;!#J,:6!#J,'!sP$W!#Z>'8!sn$3[O2f9O3!sw+!#:C/5O2S4X!#L&$!s:$4W!#:w%8!#:w'O2S4YO2Q13Q4Y!#;M,tf7!#CA'8!#CA2!#Jt:!#JzNE!#K$$!s+$;f0Q3zQ3k!#J~1!#D@/<f3f7f8f:fA!#K&%>!#<-,!#DPN2Q4Kf0O6!#<g+!#;n'!uu$5!#BO&Q4DO3ei2F2Hi!sS$FQ48Q4:O!z$%Fi2G1i!s1$G!{0$=!sr448f1!sr-!vB-Gg00X>S4Zg02Y6p,1mfBfA!x9$g02ZdfBfAf@f?O4S4[Q2J!#E^-7f@O1Q27Q47f?O1!s7&O2S4\O4S4]g02\R!su$2S4^O2S4_O2g02^=!sf'B!#~U$47Q27f!$5+$!#gq$4`O1S4a!s8/b!{|$ApB0000fBfAg02`3!v$$;!sr'4bf0!#Fi01f0Q47fCO1!#EG&!sF&14Q22Q23fB!#~f%S4c!sX%Q25f0!sT'S4d!#@,N@fI!su$Q!#B$&fJ!}\+Q23fJ!#Th$4eO2Q1=!s5+f!}o/G!s=&!#UP-Q1=fK!sS&g!|6&g!$$o/Q2L!sH&Q!$$Q-1=fL!s^&hO2Q11Q4h!$$[/Q2P!sH&!$#l,3fM!s9%!$$O+Q2S!s;'!sN+1=fN!s9$fN!sM,3!s:&!sG&O!s3+2@fMQ1@O2S4iQ!$+d+@!$+d$4jO1S4k!vT&N!vT'@!sw&@!~[%=!s2+!$%T'4lQ2G!s=&S4m!$+K&!s4$n!v_0O!s<&o!v_&o!sq&!so'pQ2L!sK+q!so$@!#LK%r!vp'@Q1=fP!sJ&s!vp&s!$+M04tQ2P!sK+uQ4j!vv,Q!s<$!$+G-4vQ2S!s>&S4w!sT,1=fR!s<$fR!sS,xQ23!s=&S4y!sM&S!s6&z!w,&U!s6&{Q!vo+V!vo0V!vo-!s2%S4|!vr/}Q2G!s@+~Q!vg2W!s?%50!vg%50!vg151Q2L!sK+2Q!v\2X!s?&!$I5$Q53!v\154Q2P!sK+5!v\0Y!s<&6!v_/57Q2S!sA+8!v_0Z!s<&9fZ!sV,!}@$!s@';!sP&[!s6&!t9%!#K,P!#J^&!#Jz/!s/$3n!s/'!#jO'`!#ii,hO3S5=!#J^$!#Jb'!#J`<!s+/wf7!#R<,2!s='!s8%f3Q4OO4S5>O4f!se2!sH&7Q2uO4f7Q2t!#KD~!#KDJ6!$FN$2S5?!#~005@!#KL~!#KL&!tS%9O2S5A!#k26SO3S5BQ5?O3S5C!#KhK!vT]!#G^E!#|l&3!$2e$5D!vQ+EQ4Q!#Nz~!#Nz85DO3S5!#X_&O8S5G!#Ks_4PQ37Q5A!#K12!#LgWGQ37Q4P!vA+H!uYJ^!#lh0!xv$I!uY-J!#J?h!#J7P!#I|-6Q!#|H,!#mB-8O2f;!#m793vf9!#8=,5KQ11f7f8O2S5LQ5LQ11Q3y!#I6%7O2S5M!#H@E!#HF^13fG!#@6$5N!u7&@O2S5Of@fGf`f^!#H`+fAfHfEfFfLfMf[f\O!#H7$<i2H3H2!#Gu$Hi2I2r!wG%Ii2J2q!s2%Ji2K3H25!s3$Ki2L3H2!#^>$Li2M3H2!#fm$Mi2N3H!x/&Ni2O3H!xB&Oi2P2r!s2%Pi2Q2q!s2%Qi2R3H2!#}3$Ri2S3H19!s3$Si2T3H18!s3$Ti2U3H17!s3$Ui2V3H1!u$%Vi2W2r!sf%Wi2X2q!s2%Xi2Y3H1!u$%Yi2Z3H1!u$%Zi2[3H1!u$%[i2\3H1!u$%\i2]3H1!th%]!s+$!#KY%i2^3H1!t$%^i2_2H!ts%_i2`2H!tr%`!s+$!#op&11Q25Q4cO2e!#H4'9fBO1O6!#KL&!#Gx%!#Gf&f0!#IJ+B!#I8,5P!$C&%!s5&Q!#H`9Q4`!#Ha&5R!sy%!#H|+C!y;&SO2Q14f0!sw/T!sw,@!#IM%!#HV+C!#HV+!sc%=!sr+U!#HL0C!#HL7D!sS&V!#A&%V!#HL3D!#HL7!$Je$S5W!#@|%W!#HL3E!#HL4F!#HL6F!#HL4!|A'XfG!#HO-!s='!#jK$=fH!s6&Z!t,$@Q27fH!vW,!vG1Q27fI!vt/[!#L/-Q5[!un&Q1=!s3,!v]-!s;'!v^2Q27fJ!s}/\!tb&]!vn&]!vn3Q!sI&!vo2Q27fK!so/^!so&_!w#&_!w#3Q!sI&!w$/Q27fL!sl/`!w86Q!s<'!w9-Q27fM!s_/a!sI%5a!wG-Q!s<'!sY+N!w5310Q4iQ4lQ4mQ4pQ4qQ4tQ4uQ4vQ4wQ4xQ!#IS$!#II$4{Q4}Q4~Q51Q52Q54Q55Q57Q58Q5:Q!#FA$!#F7M!#F41!#F'4!$K?+lQ!#Eu$S5b!#EvP3|f6!#Ev=6Q2uO4!#Es4tf6Q2wO4!sc/!#Es~>Q!#E6~!#E6+!#cj$!$@~'8!yR%c!$@F,!ye&dO3S5eQ3JQ!#E=~!#E=&5EQ3E!uv~!uv'!#G{$!#DJ,!#CS_5AQ3BQ5c!#hR3!#CPJ5IQ5d!#n#,!$19m!#CB@!#fP$7Q!$105Q27f5!#3+-4Q3f!$130IQ2JQ4Vf:!#C\<!#g$,S5fQ13f6f7!#5o$4X!sJ$y!t2,O!#dsj!#CM+5NQ!#C9%_f`!#C//ZO!#dJ$!#dV$!$?`$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#AI/!s+$^!s+$_!s+$!#A634cQ14Q5R!}^/gO2eQ4aQ49Q4`O1S5hO6!#AV3!#@f$!#@S'5TQ14!#c7$O2S5i!#A61!#c8&Q!#iu%2Q23Q5P!#:}%jO2!y40f0Q29O2S5k!#A+,!#Aq&!#=d+5P!#A-,j!#=M%P!#=M6P!#=M:C!un/l!t]&m!#=M%m!#=M4l!#=M:D!so/n!so&o!#=M%o!#=M4n!#=M7E!sl/p!#=M7p!#=M7F!s_/q!#=M%q!#=M/q!#=M1G!#=M5!#g4L!#=w~!#=w%Q!#=n75b!#=?1S5r!#=B1!$97$!#=G04Q2tO4f4!#<i~!#<i'5E!#{0:6O6!#:1~!#:1&e!#:1n!#9N%cQ3CO3Q37!#=o,6!s%j!$woO!s$%S5sO2S5t!#;oP!#|x&5d!uA&!#;z&!#@T%}Q5I!$=9,!#<%]!$F03!#Wf-4O2f5!#;m74!#;m04Tf5!#4z,11Q14f4!~>&!#ki%!#z''3O2S5u!#<V1i!#{_%3iO!#yR<!#;Q<:f0Q5NfGf_fAfHfLfMfXO!#SR$!#;4~!#;4y5g!vI$5Q46O2S5vO2e!#U?'4aQ5h!#:w'!#:O$4<!#9u$S5w!#v$PF!#k8%x!#nd+GQ!#nd-G!#nd,!s2'!#@l+yQ2G!s=&S5z!#na2H!s?&{!#:F%{!#na1|Q2L!sK+}!#na2I!s?&~!#:;%~!#na060Q2P!sK'61!#na/J!s<$!#n^-62Q2S!s>&S63!#n^/K!s<$fK!sS,4Q23!s=&S6!#3K$=fL!s6&6!vY&!#uD%67!vY,O!vY0O!vY'4o!vR-68Q2G!#u8&69!vR0!#t{$3Q4s!vH16:Q2L!#t{&6;!vH3!#tf%6<!vH%6<!vH2=Q2P!sK+>!ur,4y!vA0?Q2S!#u,&6@!sM-zfS!sL,AQ23!#uC&6B!v:&T!s6&CQ1!#R^Jp!#pg>!#QX%4!#p-$!$D102y!#;XD3?!#Nm{!#pZK!#m%%6D!$<}3S6E!#RJ~1!$\[1OQ6DO3S6!#<U5!$jY&!#N3jQ3jf0Q5OQ2Xf@!$16<Af1fEfF!$e@&!t:$!s+%!#6z~!#6zI1AQ25!#6o-!#J815kg00o;Q4!~_'G!#Is+!#6yK5xQ5yQ5zQ5|Q5}Q60Q61Q62Q63Q64Q!#3z$!#3p$67Q68Q69Q6:Q6;Q6=Q6>Q6?Q6@Q6AQ!}8%!}-5g013H!tq,!%0=&4N!#<y%!$&{%6I!s?&!u;%!#<Z+S6!#4B'NO2S6Kg00^nS6Lg014L!t#%f1O3!$2$$i2a2Ha!u{$aS6MQ6KQ6L!sf&!t$0!sF$N!t{$!$O\2sQ10f!|?$O!$OGH40Q37g00nX!{L$!#;N$NO2Q4>!%@R$3S6!#sr&!{FA!xG&45!t{'124f0fCO!sR%<i2b7__sat!s]&bi2c!s7&!#lg$c!s+$!#>v~!#>vJv!u9$!zz+O:!w2$!x:$!$6@$f!$+^$f0Q5Q!#=n$QQ4@Q4C!{'$!x:$d1s!v6$dg02b>S6Q!v>%g02bl!s1+caO3S6R!#Su%O4Q!sM'Q6RQ4bO4!zM22dFS6Sf@!z6&TQ5OQ6I!#>j+B!#;8/!zC'UQ6S!sA&S6V!sT%fBO2!sa0D!sF&W!sd3X!#9q/!#eH2_!$+;6gO3O3S6Y!#e=I!$'p'3|!#dv,3{f3!#N~-S6Z!#:OC!#9c9<!#N_:5O6O7S6[!#MH`GQ37Q3N!#}tg:!$pf06\!#:IIA!tR0S6]!#:1W!#L50!{X%2W!#3W$^!%Vd%f3!%W5&3f4O2Q4U!yF/!#4S,!#K'4:f0Q2XfD!#{H,Ff3fAfBO!#y>$<i2e!~r%!#xA%ei2f!s7&!u0%!%#2$D!$^G06TQ6UQ6VQ6XQ6HQ6JQ6MQ!#5x8!#5n,!#R|\3N!#R|'!#QIRNQ37Q!#6P'!wgC!wO$1!#xm%!#Ol,f1!#8`24f0fGf@O!se%!#>E$e!vP%i2g!va&!#6f$gi2h!s7&!#|m$!$}0$DO<Q4ZQ4[Q4_Q4ZQ11f@fBO!$M2%fAf?O2S6_!s5$!#Ik&!#47$!$@E$6`!sA0?!sA/aQ2JQ5OQ11f?!u:$S6bO2S6cO2S6dO2S6eO2!xB=!zM&!$ci7!#[E$!#3,&!xKaN!$X`/S6f!xC+6f!|ZIS6g!|N'1f0!|7'1f2!ws1!|$%S6hf0fFfDfAO3!w~5!{P&4ZQ6_Q6e!{Y>gQ!sp$CfEf?!spB`Q6d!sp<!#88>!#vQ/a!#vA>!#7ND!wc;o!#6:`A!#]E,@O2S6i!}R36]O8S6j!#^aD!#8abNQ!%;$-S6k!t?D!#87+6kO8S6l!#7ge3kQ6IQ3k!#=a&m!s/%!#8#+2O2S6n!%gn$<Q10f!}g'oQ11f4f5!s?+!%N@-!#8>]Q6Wf1f3f<fB!#\F/!zg5aQ6c!zgI!zp;!$ia%aO2S6p!$En23nQ2b!$EAU!#~I-6!#@?0!s+&u!#Sp/6!$E+a!{WE!#y44!{GG!#U2D!zrE!#hd@!tk:!srW!$kS$!$A6K!$@a,!|U'!#TOk!z783wQ!|j/6nf7O2Q6oQ5LQ13!$?5$Q!$?5%<!$c7%!|u$q!|_>!|qI!%+R82XfCfEfF!}10!$86$@O2f2f3f;f?f@fAfB!$`D/!}>45OQ6b!}>F!}2+6Y!|^B!#Id%!#=V,2!#q]N!#IZS4O6!#HchN!#9D6!ykN!yS-2JQ6^!%Fz$1f2f1O2!#7L'!x\:!xD%!#G_,Df3fBO5!x&<!#B'>!#G;rN!#G0/S6r!vA,r!#FaHf0!#FY,5s!#FY3Cf=!#FY6!ub%O4!s$'Q4[eQ4ZQ4]Q4^Q!%fz%!$dF'@O1Q4\f1!$c~2@!#~8%S6sQ5wQ2@!s8&S6t!$Al+AQ!$cD-!%db%6uO2Q1=!s5&!#hn-vQ2G!sL+w!$Ay2!$Bq$S6x!#hx$6x!sf&!sd'yQ2L!sK+z!$#g/5U!#\k$5U!#hn1{Q2P!$CO&6|!$A{/D!$#B2S6}Q2S!$CP&6~!sT,5WfE!sL+7!sd$!$C>%7!vS%=!$B\%S72Q!#_i~!#_i%!$=QB!%$f'!%Gd'iO3!#F16l!#>'&!#>]'!%`u&!#>[4!#W|/mO3O3S7!$]--!#>mJ!$=y+!$=_%!s=%tf3!$>323{!$=~P!#ka\!%ZSU6iQ!%ZN174!tM+!#XiC!$\106iQ5?O3!#lO,9O1O2S75!%$}M!#lh~!#lh$!u-$6!$&1i75!v^0!uTD!#[:,_!#@MqB!%W^B6^f6O2Q4jQ!%W5'76!#Iz+!#w?%f7!$$a$O!$=$/f:!$}7,Q5fQ6qQ11!$<f$S77!#5U%!%FGA!#A#U!s+$;!#pA'3f@f2fW!$Xu/1f8fEfFfOfU!#@~/!#p8~!#p8L6s!$VR%@!$;z$@!$;z,!$wd0AO!$wd26sQ!$w?R!$Rs$!#:y+H!#:y/!$S%$O2Q5Z!$Ud0!s?%!#:i2!$x4$S78!#:i$78!#:i/Q2L!$xV'!#:c,4f!#:c$4f!$;22!$x@'!#:],!$x=%79!$:|0!$x3'!sQ'4hfL!sF,3!$ws&!#:T$!$wm&!$P|~!$P|A!#:W@6p!#:W'!$pL/!#:W<!#R?%bO2!sU-!s{13nO3Q7!$pd0!#:\J!s+%sQ10f8O2f8!#R4,!s2/2Q!$pj=8!$#b$8!#SG+!$<B/!#Rv[!#9wJ4P!#9w5!#9r%>O2!#:#+G!#:#':!#:#M!#8\:!$%6C4Q!$Su~!$Su+!uv%!$SG~!$SG-!#N?8;!$@TH!$p2a7:!#<S8!$nV-!#<1eEi2i4__x!s:%i!#<EG!s%%!#<568!#<5913f!#6F15K!$>Q/9O2!#M$$1!$>Q-!%:g-5O2f:!$>K-!sG$!#6A$Q11f8f9!#Jg%M!$>O%8O2!#=0K!#=6N!$oG$i!#=B2NQ5Of3f@fGf2!$o;38!$S4'Vf\O!%8B$!$?$~!$?$y25!#=r9!$/<06s!y:$!#rG%!%8U$@!$#L$O2Q!$R}3!#Qo'?!y:&S7;!sg+!sD&6uO2S7<Q27f0Q7<!so9!$Sn-!sR$Q6s!sS+!$ST+6tQ6vQ6wQ6yQ6zQ6{Q6|Q6}Q6~Q70Q!#O~$7!%4G&F!#?C1!$@W':Q5YO2Q5X!#?<0G!#?<45Z!#?2$5Z!#?23H!#?24!#?`$1Q78!#?23I!#>_2e!#?$1!#?S24g!$?g+Q79!s9$h!uO$!#B>N!$<v$!$?w+U!$?w/!%3Y$!#V6$!s2'!v//!s:%!$?x0|!v/%4|!$'f/Q2L!%3`%!$?r/!%3S$1Q50!v/4!%3P$!$C+/X!#wN+!v6,X!sN21=!%2t%fY!sM+56Q10Q59!uk&\!uk2]!uk0]!uk-]!uk6]!uk51=f^!#q~$7=!#E2%=!uu4^!uu51=f_!s^&>!y0&>!v#4_!v#5`!v#7`!v#5a!v#%!$oL-!s:&!sG&b!s3+!$WI>10Q!$W1?!$/;'!#V3'5Q2w!#Ak_!%0;nIO2S7?!#<['!#>887O6S7!#@u~!#@u&7!$BH,5BQ7?!&1ki!t#$!$'kT!$V6&!$U}$5IQ3^O3!$VA-3t!$VA+3t!$VAh!#?x$!#n`6!#6Z$3wf6!#>p45Q!$j}$6!$V6/f5!$V--5uQ27Q3iQ5u!}z%4Q4X!%R`&XO!$V#V!#>^$!$V,'dfAfHfOfLfMf^O!%&g$<i2j3H3!uw%ji2k2r!$$i$ki2l2q!s2%li2m3H3!%'M$mi2n3H2!se%ni2o3H2!#y[$oi2p3H2!$3'$!&2[$!#?-~!#?-s14Q6sQ27Q7;Q6s!#=6$!$W50!%PF%9f?!#?F$!#?V0O9!#qy>!yI7!%Bm3!$<|K!#OO&5!#P2/!#{p0!#53%5!#{cI!#4\W6!$;P/Q7@!#rdb!}p%S!$7a4S7A!t$aSQ!%=5lNQ3B!%el-!sr^!%>u$!$@#K!%>H-!ww96fg02e7!tA9>!xUY}!tr17AO7!%bL0!#6Ma!#OA=!#~%$5!#5~&f!$p$%!#tw&3!&,;&3!&pw&7!s/$5LQ2JQ77g01T4f<!#A$%28!sU%!sp$7!sp,O!%`2H!#6oI!#N='!#PX'F!tC+!%6<&>O2O2!$#%$!$BH-EfFf3f>!#~u'!$zc-!#~u1^e!#@6$i2q2Z!#6'$qi2r1!#5p$ri2s2Z!s2%si2t2W!#7e$ti2u3P!%<A%ui2v2P!%=g$vi2w2P!s>%wg02e[p,1mf;f:f9f8O5ei2x2H!w}%xi2y2H!x7%yi2z3H5'!s3$zi2{2H!xV%{!s+$=!s+$@!s+$A!s+$Bi2|3RHI!s3$|i2}3RLO!s3$}i2~2h!#UE$~i302lopB0130o").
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
