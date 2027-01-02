(* reloc14 f3e1c5f72b60a2b1caba5f3889348104 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORT23 fixups_t6 (a2): auipc intermediates re-derived from the     image via reloc23.auipc_results(u0):       ->       (auipc at old errmsgidx+0x64);       ->       (auipc at old errmsgidx+0x64) *)
(* PORTED by                                  port-file        zu0      nu0 from                                          
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]




















 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzAdlerLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0Fuzz_adlerA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathCrc CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_adlerB () := KReplay.lz_vm "#$$~C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z!sD/4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tpD!v,>1Z!u~/!tp-4True01C!t'@4BvWf!sIA7Z_to_bv!t382ex01!v?83and00I!v@[6CatSim6msteps00C:!soZ5WorldMTgt_checksum_fuzzer_dsl!sQ%1M?loaded_segments!xHfmkstC;!smZ4D17b2DU2Ck=U0Fuzz_adlerA4CK16!tl\7FuzzLib6lkeeps!tmtB3UCK!vZe6regupdK!yn<1K!ynj2!zz29Datatypes4bool00!#5MH6bv_eqb!}\@1!v6fv_addi!}fA9bv_signe!v^92eq!}h4!ul,6option00K!sHC2!uEe9step!uH%!zGf;!zG&code@W!zN%32_z_x324!t/tF!t/3!y>:?!s<2>!yN$!sE+8is_ecall!totD!to2!#;&=N00!yiA;bv_un!yk%!sPA5!{o$C!z776eq_ind!sB88!sB%_rC56Stdlib6ZArith6BinInt1Z3sub!z0\5FuzzZ5zv_eq!}Z@3!tN<6modulo!zg~!zg$8!zg~!zg$8!z#~!z#$8!vA~!vA$c!vA~!vA$c!vA~!vA$c!vA~z_x330!vA~!t/zD!t/~!t/$!vA2!#8`~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA14!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA15!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/zD!t/~!t/$!vA16!#4:~!t/zD!t/~!t/$!vA2!#4:~!t/z!vA24!#]f<add!#i;j1!#^Wa7z!#g~%!#mm[SeqExec9getr_zero!sq]WalkTacA!sq$!#lv$s_miss!#h`;4list!#l8>prod!#iH=!sF%1!t-B!w'c;!w'&_!#cO^!v<'@!v<0hitK!#o,@2!#l=C1!#sZc:!#sZ$_upd!srd;!sr&refl!ss\<RefMemcpyLib?not_in_regs_dec!vOB1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler_fold adler_blocks csub lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : FPState}.

(** kept by every body path: sp gp tp (everything else is scratch or spilled) *)
Definition UKP : list reg := [2; 3; 4]%bv.
(** kept by the block loop (writes ra a1 a2 a3 a4 s5 s6 s9 s10 s11) *)
Definition ULK : list reg := [2; 3; 4; 5; 6; 7; 8; 9; 10; 15; 16; 17; 18; 19; 20; 23; 24; 28; 29; 30; 31]%bv.
(** kept by the check-literal setup (writes a0 a5 a6 a7 t0..t6 s0..s5) *)
Definition UCK : list reg := [1; 2; 3; 4; 11; 12; 13; 14; 22; 23; 24; 25; 26; 27]%bv.
(** kept by the long-path head errmsgidx+0x1c ->         (writes a0 a5 a6 a7 t0..t6 s0..s7) *)
Definition ULH1 : list reg := [1; 2; 3; 4; 11; 12; 13; 14; 24; 25; 26; 27]%bv.
(** the literal spellings the walk produces *)
Definition AMAGICv : Z := 4223091239536077.
Definition NEG5552 : Z := 18446744073709546064.   (* 2^64 - 5552 *)

End FXG.
#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).
Section FXG. Context {fx : FPState}.

(** [not rd, rs] on a Z-spelled value *)
Lemma zv_not : forall a, 0 <= a < two64 -> Z_to_bv 64 (Z.lxor a (-1)) = Z_to_bv 64 (two64 - 1 - a).
Proof.
  intros a Ha. apply zv_eq. rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- a)) with ((two64 - 1 - a) + (-1) * two64) by lia.
  rewrite Z_mod_plus_full. reflexivity.
Qed.

(* DCE: removed Lemma CKR_ULK *)
Lemma CKR_ULE : incl CKR ULE. Proof. incl_dec. Qed.
Lemma CKR_ULB' : incl CKR ULB. Proof. incl_dec. Qed.

Section UADLB.
  Variables (m rom : word -> option byte) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.
  Hypothesis Hl0 : 0 <= len0.

  #[local] Abbreviation BA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m).
  #[local] Abbreviation BS := (bytes_at USEGS m).
  (** the whole payload *)
  #[local] Abbreviation PL := (bytes_at USEGS m adr0 (Z.to_nat len0)).

  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption|]; first [assumption | solve_lkeeps | eapply lkeeps_trans; eassumption] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].
  Ltac step_auipc F D := stepi F D; znorm;
    try match goal with |- context [regupd _ _ (v_auipc ?p ?i)] => wlit_closed (v_auipc p i) end.
  (** a just-written negative literal respelled as [2^64 - k] *)
  Ltac negz :=
    match goal with |- context [regupd _ _ (Z_to_bv 64 (Zneg ?p))] =>
      let v := eval cbv in (18446744073709551616 - Zpos p) in
      replace (Z_to_bv 64 (Zneg p) : word) with (Z_to_bv 64 v : word) by (apply zv_eq; reflexivity) end.
  Ltac ld_amag F D :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := Z_to_bv 64 4223091239536077);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with AMAG by (unfold AMAG; lia) end;
        apply rd_amag; exact Himg
      | exact amag_bs_v ]
    | step_simpl; gres ].
  (** [ld rd, off(sp)] of one of the two stack literals; [E] : the rdn fact *)
  Ltac ld_slot F D vv E :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of E with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact E
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  (** a register fact transported through [lkeeps] *)
  Ltac kept K H r := rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact H.
  Ltac ck16 H := pose proof H as CK; unfold CK16, NEG in CK;
    destruct CK as (C10 & C15 & C16 & C17 & C5 & C6 & C7 & C28 & C29 & C30 & C31 & C8 & C9 & C18 & C19 & C20).

  (** [lkeeps] into UKP from any of the finer lists *)
  Lemma lkeeps_UKP : forall l r1 r2, lkeeps l r1 r2 -> incl UKP l -> lkeeps UKP r1 r2.
  Proof. intros l r1 r2 H Hi x Hx. apply H, Hi, Hx. Qed.
  Ltac toKP H := apply (lkeeps_UKP _ _ _ H); incl_dec.
  Ltac kp_chain := repeat match goal with
    | |- lkeeps UKP ?a ?a => apply lkeeps_refl
    | |- lkeeps UKP _ (regupd _ _ _) => solve_lkeeps
    | H : lkeeps _ ?a ?b |- lkeeps UKP ?a ?c =>
        first [ constr_eq b c; toKP H
              | apply (lkeeps_trans UKP a b c); [toKP H|] ] end.
  Ltac postK := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka | kp_chain ].

  (* ===================================================================== *)
  (** **        : the sixteen check literals and [s5 = 15]                   *)
  (* ===================================================================== *)

  Lemma uck_run : forall regs (p c A B : Z),
    getr regs 11 = Z_to_bv 64 p -> getr regs 12 = Z_to_bv 64 c ->
    getr regs 14 = Z_to_bv 64 A -> getr regs 13 = Z_to_bv 64 B ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x324)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x368)) : word) m rom)
      /\ CK16 r /\ getr r 21 = Z_to_bv 64 15
      /\ getr r 11 = Z_to_bv 64 p /\ getr r 12 = Z_to_bv 64 c
      /\ getr r 14 = Z_to_bv 64 A /\ getr r 13 = Z_to_bv 64 B
      /\ lkeeps UCK regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_adlerB ()) [] "#'+3p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%'g003jS1?Q1<g004DS1@f4g005KS1AQ!tF$5nS1BQ11Q!tY%CO1S1Dg006LS1Eg006hS1FQ15Q1DO2dO3O2g007KS1GQ1;f3O2S1HO3Q!t2$Q1@f5Q!t$$Q1B!u4'1!u7+IO1S1JO1S1KQ1EQ!s~&K!s~&Q!so16!so11!so/LO1S1MO1S1N!so-N!so97!so-1Q!tS%OO1S1P!sb-P!sb/g0081Q1=Q!vq$8KS1Qg008fS1Rg009oS1Sg00;^S1Tp,2fxf9!t1$;!uk12!s2-1!s8-!s2%OO1!uB%U!s/%O1S1VO1S1WO1S1X!s;'O1S1YQ1EO3S1Zp,1mp,3romO5Q!tJ'0!tJ4!tM2!s8+!t8+!s}%[!s3/\!t2&]!t2/O3Q!up$<eS1^f0O1Q1Q!vv,0!vv12!yX&_!sw%`!sw&aO2Q!yB$!sN'!x&$bO1S1cO2S1d!t3$!s|6D!sg&e!sg'f8O2S1f!sV;K!sV&g!sV+7O2S1h!sV;N!sV&i!sV+6O2S1j!sV;P!sV&k!sV+5O2S1l!yE$><S1mg00?DS1nf9f0O3O2!s$/i201rpB0120g00@ZS1oQ!s%Rf8!w7-_O1S1p!ta&q!w$1!s%~!s%y!x|$r!yN%sO1S1tO1S1uO1S1v!s<%w!zy/!s$uS1xO1S1yO1S1zO1S1{!s>'|O2S1}O3S1~!wD'c!w<%20!w<12Q1{O1S2!s_%22O2S23O3S24!w}-9O1S25!sg&6!sg-2Q!s_'7O2S28O3S29!|o18O1S2:O1S2;!sg&<!xf42Q!u6$2=O1S2>!sw%?O2S2@O3S2A!sw-4O1S2B!so&C!tX1!s_&DO2S2!sF$F!s_-IO1S2G!s_&H!uz3!tH%I!sg%JO2S2KO3S2L!sg-LO1S2M!sg&N!tH1!s_&OO2S2PO3S2Q!#8T0M!sF%R!sd&S!{_72Q!x7$2TO1S2UO1S2V!s\%WO2S2XO3S2Y!vx1!s|&Z!s|&[!tb1!sd&\O2S2]O3S2^!tb1b!sF%_!sd&`!v14!tR$a!sL%bO2S2cO3S2d!sl-rO1S2e!sg&f!tM1!s_&gO2S2hO3S2i!s_-!y&$j!s_&k!x}6!u|%lO1S2m!so%nO2S2oO3S2p!u|17O1S2qO1S2r!sw&s!tX1!sg&tO2S2uO3S2v!v#02q!sF%w!sd&x!v#4!tU$y!sL%zO2S2{O3S2|!tU0!sl'}!sl&~!tR1!sd%30O2S31O3S32!wS1!#9t$33!sd%34!#5p92Q1xO!~_/35O2S36O3S37Q1aQ1dO3S38g00AcS39Q1RQ1S!#<b'8Q!#<{0S3:!sB'Q38Q!#<40S3;!#9J%^Q38!#<30!sT$aO2S3<!tA&=!sE4eO2S3>Q1hO3S3?!sE4gO2S3@Q1jO3S3A!sE4iO2S3BQ1lO3S3C!sE4kO2S3D!vD%f4O2S3!vV$FQ1mQ1nf8Q38O3S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3Mg00B>S3NQ1SQ!v%,g00CGS3O!#A}$CgS3P!wp$!wv%p!#B\,pO2!us$!~L&g00DTS3R!sH,3R!sH&SO3f8!#;S$3Qg00E2S3TQ1@f8Q3SO2g00F;S3UQ10Q1JO1S3VQ1AQ3V!xp$wO1S3W!s|&3VQ3W!s|&XO2O2O3n010!s#$20001Q3T!t]$;Q1Y!tX';Q1Y!sZ&Y!sy$7O1S3ZO2S3[!#B|/3;g00FcS3\g00G=Q1<O1S3]g00G_!s3$O2S3^g00HAS3_!yP%1Sf8Q3Y!sn,g00IMS3`Q3QQ3SQ3Xg00JnQ3\Q3Og00LOS3aQ3`O1!uo$MOO=g00O0S3bQ16!#C6$6f1!z0,6f2O1f1f0!#GE%>g00ONS3cf3f2O2Q!s/$1O2O3S3dpB1000!sN%Q3cf2f1!sI%2f0O2!sh&6f3O1!sA$3!sV%S3eQ3d!sB&4O1!t$$!sB&g00P8f2!tO%f0n20!w6'12!s-%0i212b2pB0121i222b1!s2$2i231n!s1$3S3fQ!uW43epB1121!s+$2!s+$3S3gf0!wy$!#GF7XO1S3h!~_,i!#39%j!xf$ZQ!xD%kQ3\!uw$iO2!v&+Q1;Q3j!v+$!s1$kO2O3dO4i241HpB2124!|t'!tI$!t&$!yV&3i!yV&lQ3[O3g00P\S3mQ1<Q3j!sY$!#3p-Q1of:Q1q!tb$@f:!|K&3!#;G%3nO2Q3UQ!{L+!{D$O3O2S3oO2O3f0!#JR6Q!#ESU!tT$1}O3S3pQ20Q23O3Q26Q28O3Q2<Q2@O3Q2CQ2EO3Q2HQ2KO3Q2NQ2PO3Q2SQ2XO3Q2[Q2]O3Q2`Q2cO3Q2fQ2hO3Q2kQ2oO3Q2sQ2uO3Q2xQ2{O3Q2~Q31O3Q34Q36O3!#7?&!#6_3qO3i251b!y8$5g00Q8S3r!vl$G!w;$RO2S3s!v}?f0Q!vQ%Q3j!~$1qO3!s~%Q!sy-g00QVS3t!wQ$B!#QO$2O2!t0<!}&$!t$<g00R3S3uQ1|g00S8S3v!sy$!z;%g00SVS3wQ!s<'!{10!s%~!s%m:O1!s$~!s$<S3x!#8$$!}E'}Q1<e!y''!vl%O2S3yQ1<eO3Q!}>%!sL$!x55;!x5:!|c^;!|c,z!|c~!|cW!{[,N!u~/3p!uu;3OQ1=Q!#=y/c!#=y,c!#5M%{Q3SO3Q3pQ1o!st${!#52$!s2$S!#4}1!#Di'1vO1S3|!xB%}!#=X,}!s}&~!#=X31!#=X$3l!#7p$4!#5`03qQ3^Q!#<h+!tM$l!#<i/T6S41!tn$SQ3~g00UW!#<i$Q3aQ41!#<d%W8O=Q3fQ!#9c:1Q!#9[,42!#7^$43!ti$j!ti&4!#9[%42!#9[143!#9['44!#9[%!#9V5!s}$!#9V%42!v0%45Q40!{9+43!{97Q1of<!zA+46Q20!wS&46Q!#9R4}!#9R&47!#9Rm!tE%23O3S48!#9H~!#9HN49!#8C2@f;!v1$S4:!vi8!v\'f0Q!v=%Q43!v>0!sy,S4;!s|&3sQ!s2+!#4C%!#9H'!#ct'4<!#9P:!tC%f0!t;?Q3uQ22Q3v!sx/=!#@d&wQ4=Q!#5{123!#5{,4=O2S4>!#5v/2!yc<=!yc,?!th:!y=\?!y=,@!#5z~!#5zd48!uk;!#5z425!#5z+25!}q&A!#5z$48!uo$8Q4A!}M'8!#5z82Q!#5r%4B!#5r+4B!su&C!#5r:45!#4/%D!yS2!#5r148Q45!#5r/XYS4E!tf$SQ4Cg00Z:!#5r,E!#5r%[[!#5r@!#5x&1WO1S4FO1S4G!#6&+H!#6&%I!ty$3!ty&J!#6&&H!#6&2I!#6&+J!#6&=H!#6&,H!v@&KQ4D!#6&+I!{E:Q1of>!{H'!zL,LQ26!wf'L!#654!wY$!#65$M!#65j!tB%28O3S4N!#6&~!#6&GO!#6&4=!#6&%P!#4e8!vQ&f0Q!v2%Q4I!z@1!sy+S4Q!#6&,Q!#6&53Z!#5u<LQ26!#43$!t-;Q3uQ27Q3v!#Ty$4R!#5p,R!#5p38!#5p-RO2S4S!#5p08!yQ>?!yQ5T!tn:!y'YT!y',U!#5p~!#5p]N!u`;!#5p5;!#5p,;!}_&V!#5p%N!ug$NQ4V!}0'N!#Dl;!#Do$uO1S4WO1S4X!#3e$Y!#6$,!#Zr%4Z!#6$;K!#4,%!#[+04O!#6$2NQ4K!#6$/]<S4\!tv$SQ4Zg00^]!#6$,\!#6$%`>!#DtB!#5p-]!#5p%^!ti$I!ti&_!#5p&]!#5p2^!#5p+_!#5p=]!#5p,]!v0&`Q4[!#5p+^!{E=Q1of@!{H3!zO,aQ2<!wq'a!#5{5Y!#5{'b!#5{g!t?%2@O3S4c!#5p~!#5p?d!#5p4?!#5p%e!#4`8!vF&f0Q!v#%Q4^!z01!sy+S4f!#5p,f!#5p52B!#5p<aQ2<!#4$$!t-;Q3uQ2?Q3v!#s2$4g!#5p,g!#5p3@!#5p-gO2S4h!#5p0@!yQAA!yQ=i!ty:!y'Vi!y',j!#5p~!#5pUc!uU;!#5p5B!#5p,!#Ck&k!#5p%c!u_$cQ4k!|}'c!#Db:!#5`&l!#5`,l!su&m!#5`;`!#3u%n!yN2!#5`2cQ4`!#5`/a_S4o!tf$SQ4mg00c@!#5`,o!#5`%da!#DbC1Q!#DZ$p!#5h+q!#5h%r!tq$^!tq&s!#5h&q!#5h2r!#5h+s!#5h=q!#5h,q!v8&tQ4n!#5h+r!{=@Q1ofB!{@;!zJ,uQ2C!wt'u!#5s5l!#5s'v!#5sd!t<%2!vM$w!#5h~!#5h7x!#5h4A!#5h%y!#4X8!v;&f0Q!ut%Q4r!z81!sy+S4z!#5h,z!#5h6G!#5h<uQ2C!#3m$!t-;Q3uQ2DQ3v!$%;$4{!#5h,{!#5h3E!#5h-{O2S4|!#5h0E!yQDC!yQE}!u+:!y'S}!y',~!#5h~!#5hMw!uJ;!#5h5G!#5h,G!}_%50!#5h%w!uW$wQ5!#]s'w!#bH=4WO1S5!#3]$52!#5p+5!#_>%53!#5p;t!#3}$54!yV2!#5p2wQ4t!#5p/fBS55!tn$SQ53g00gc!#5p+55!#5p%iD!#DRC!#5h+56!#5h$57!ti$r!ti&8!zq&56!#5h157!#5h'58!#5h<!s}$!#5h%56!v0&9Q54!{=+57!{=CQ1ofD!{@C!zM+5:Q2H!x#&5:!#5s4!wj$O3O2S5;!#5sa!t9%2KO3S5<!#5h~!#5h-5=!#5h4C!#5h$5>!vi8!v0'f0Q!ui%Q57!uj0!sy,S5?!#5h+!s2+!#5h/M!#5h;!t6$f0!t-?Q3uQ2JQ3v!$7<$5@!#5h+5@!#5h3K!#5h,5@O2S5A!#5h0K!yQGE!yQMB!u7:!y'PB!y',C!#5h~!#5hD5<!u?;!#5h5M!#5h,M!}_&D!#5h$5<!uO$<Q5D!|g'<!#DR:!#5`&E!#5`,E!su&F!#5`:59!#3u%G!yN2!#5`15<Q59!#5`/jeS5H!tf$SQ5Fg00lF!#5`,H!#5`%mg!#b6F!#b9$VO1S5IO1S5JO1S5K!#5x+L!#5x%M!u%$7!u%&N!#5x&L!#5x2M!#5x+N!#5x=L!#5x,L!vH&OQ5G!#5x+M!{MFQ1ofF!{PK!z`,PQ2N!xB'P!#6'5E!#6''Q!#6'^!t6%2PO3S5R!#5x~mO5S5S!#5x4E!#5x%T!#4h8!u}&f0Q!u^%Q5M!zH1!sy+S5U!#5x,U!#5x6j!#5x<PQ2N!#3g$!t-;Q3uQ2OQ3v!$BJ$5V!#5x,V!#5x3P!#5x-VO2S5W!#5x0P!yQJG!yQUX!uB:!y'MX!y',Y!#5x~!#5x=R!u4;!#5x5!$>],2!$>]%5Z!#5x%R!uG$RQ5Z!|\'R!#b>>!#bA$tO1S5[O1S5\O1S5]!#3m$^!#68,^!t5&_!#68;O!#45%`!yf2!#682RQ5O!#68/oHS5a!t~$SQ5_g010i!#68,a!#68$12J!#DrB!#5x-b!#5x%c!ti$M!ti&d!#5x&b!#5x2c!#5x+d!#5x=b!#5x,b!v0&eQ5`!#5x+c!{MIQ1ofH!{PS!zc,fQ2S!xM'f!#6'5^!#6''g!#6'[!t3%2XO3S5h!#5x{i!#5x4G!#5x%!$>R7!te&!#5x$!uS$Q5c!z01!sy+S5k!#5x,k!#5x6r!#5x<fQ2S!#3\$!t-;Q3uQ2WQ3vQ2qO1S5l!#5x,l!#5x3X!#5x-lO2S5m!#5x0X!yQMI!yQ]n!uM:!y'Jn!y',o!#5x~!#5x5h!u%;!#5x5Z!#5x,Z!}_&p!#5x%h!u?$hQ5p!|Q'h!#Dr;!#5`%q!#5`,!#_4%5r!#5`;e!#3u%s!yN2!#5`2hQ5e!#5`-13kS5t!tf$SQ5rg015L!#5`,t!#5`%6m!#bFE!#Db$u!#5h+v!#5h%w!tq$c!tq&x!#5h&v!#5h2w!#5h+x!#5h=v!#5h,v!v8&yQ5s!#5h+w!{=LQ1ofJ!{@[!zV,zQ2[!xH'z!#5s5q!#5s'{!#5sX!t0%2]O3S5|!#5hs}!#5h4I!#5h%~!#4X8!ug&f0Q!uH%Q5w!z81!sy+S60!#5h+!s2+!$6~/p!#5h<zQ2[!#3A$!t-;Q3uQ2\Q3v!$km$61!#5h+61!#5h3]!#5h,61O2S62!#5h0]!yQPK!yQd63!uX:!y'F6!#D_'S64!#5h~!#5h,|!tv;!#5h5_!#5h,_!}_%65!#5h%|Q1oQ5|Q65!|F'|!#bF=5\O1S66O1O1S67!#5p+67!s}&8!#5p;y!#3}$69!yV2!#5p2|Q5y!#5p/8NS6:!tn$SQ68g019o!#5p+6:!#5p%;P!#DRC!#5h+6!$mb%6<!ti$w!ti&!$>_&6;!#5h16<!#5h'6=!#5h<6!$+'';!sj$!v0$>Q69!{=+6<!{=OQ1ofL!{@c!zY,?Q2`!xS&6?!#5s4!x>$O3O2S6@!#5sU!t,%2cO3S6A!#5hj6B!#5h4K!#5h$6C!vi8!u\'f0Q!u=%Q6<!u>0!sy,S6D!#5h,D!#5h6D!#5h;!t6$f0!t-?Q3uQ2bQ3vQ1CO1S6E!#5h,E!#5h3c!#5h-EO2S6F!#5h0c!yQSM!yQmG!uc:!y'DG!y',H!#5h~xQ6A!tk;!#5h5e!#5h,e!}_&I!#5h$6A!u/$AQ6I!|;'A!#DR:!#5`&J!#5`,J!su&K!#5`:6>!#3u%L!yN2!#5`16AQ6>!#5`/=1S6M!tf$SQ6Kg01>R!#5`,M!#5`%@3!$EVH5IO1S6NO1S6O!#5p+!%'w%6Q!ty$<!ty&!$>_&6P!#5p2Q!#5p+R!#5p=P!#5p,!%3<$S6SQ6L!#5p+Q!{ERQ1ofN!{Hk!zd,TQ2f!xf'T!#5{5J!#5{'U!#5{R!t&%2hO3S6V!#5pcW!#5p4M!#5p%!#P\8!uQ'f0Q!u2%Q6Q!z@1!sy+S6Y!#5p,Y!#5p6K!#5p<TQ2f!#33$!t-;Q3uQ2gQ3v!$t]$6Z!#5p,Z!#5p3h!#5p-!zM$[!#5p0h!yQVO!yQu\!un:!y'A\!y',]!#5pyV!t`;!#5p5j!#5p,j!}_&^!#5p%V!u#$VQ6^!|0'V!$EV@5[O1S6_O1S6`!#3e$a!#6$,a!t,&b!#6$;S!#4,%!#UR06W!#6$2VQ6S!#6$/ATS6d!tv$SQ6bg01C5!#6$,d!#6$%DV!#DbB!#5p-!%-$%6!~}$6Q!ti&!$>_&6e!#5p2f!#5p+g!#5p=e!#5p,!#:%&hQ6c!#5p+f!{EUQ1ofP!{Hs!zg,iQ2!$<W&6i!#5{5a!#5{'j!#5{O!t#%2oO3S6k!#5p[l!#5p4O!#5p%m!#4`8!uF&f0Q!u#%Q6f!z01!sy+S6n!#5p,n!#5p6P!#5p<iQ2k!#3$$!t-;Q3uQ2nQ3vQ1OO1S6o!#5p,o!#5p3o!#5p-oO2S6p!#5p0o!yQYQ!yQ}q!uy:!y'>q!y',r!#5pqk!tU;!#5p5r!#5p,r!}_&s!#5p%k!tw$kQ6s!{}'k!#Db;!#5`%t!#5`,t!su&u!#5`;h!#3u%v!yN2!#5`2kQ6h!#5`/F7S6w!tf$SQ6ug01GX!#5`,w!#5`%I9!#b6E!#DZ$!%8P'S6y!#5h%z!tq$f!tq&!$>_&6y!#5h2z!#5h+{!#5h=y!#5h,y!v8&|Q6v!#5h+z!{=XQ1ofR!{@{!zb,}Q2!xt+}!#5s5t!#5s'~!#5sL!s|%2uO3S70!#5hR71!#5h4Q!#5h$7!#4X9!u;&f0Q!tt%Q6z!tu0!sy,S73!#5h+!s2+!#5h/N!#5h<}Q2s!~m%!t-;Q3uQ2tQ3vQ1MO1S74!#5h+74!#5h3u!#5h,74O2S75!#5h0u!yQ\S!yQ~!yQ%76!v+:!tx:!sV$!y'&7!#5hh70!tJ;!#5h5w!#5h,w!}_%78!#5h$70!to$0Q78!{r&70!#b6=6_O1S7!%`/$7:!#5p+7:!s}&;!#5p;|!#3}$7!#UR071!#5p170Q6|!#5p/JZS7=!tn$SQ7;g01L;!#5p+7=!#5p%M\!#DRC!#5h+7>!#5h$7?!ti$z!ti&!$>_&7>!#5h17?!#5h'7@!#5h<!s}$!#5h%7>!v0&AQ7<!{=+7?!{=[Q1ofT!{@~!{@$!ze,BQ2x!y#'B!#5s4!xj$O3O2S7C!#5sI!sy%2{O3S7D!#5hKE!#5h4S!#5h%F!vi8!u0'f0Q!ti%Q7?!z01!sy+S7G!#5h,G!#5h6c!#5h;!t6$!~b$!t-<Q3uQ2zQ3v!%[J$7H!#5h,H!#5h3{!#5h-HO2S7I!#5h0{!yQ_U!yQ~!yQ2J!v7:!y'8J!y',K!#5haD!t?;!#5h5}!#5h,!%6c%7L!#5h%D!tg$DQ7L!{g'D!#DR:!#5`&M!#5`,!$FM%7N!#5`:7A!#3u%O!yN2!#5`2DQ7A!#5`/O=S7P!tf$SQ7Ng01P^!#5`,P!#5`%R?!#b6F[O1S7Q!#5h+!%HB%7S!tq$?!tq&T!#5h&R!#5h2S!#5h+T!#5h=R!#5h,!$:e%7UQ7O!#5h+S!{=^Q1ofV!{@~!{@0!zh,V!zh$!y2%V!#5s5M!#5s'W!#5sF!sv&1O3S7X!#5hCY!#5h4U!#5h%Z!#4X8!t}&f0Q!t^%Q7S!z81!sy+S7[!#5h,[!#5h525!#5h<VQ2~!~W%!t-;Q3uQ30Q3v!%gR$7\!#5h,\!#5h231!#5h-\O2S7]!#5h/!sG$!yQ_W!yQ~!yQ:^!vB:!y'5^!y',_!#5hYX!t4;!#5h433!#5h+33!}_&`!#5h%X!t_$XQ7!#z5&7X!$EFA!$EI$s!#3e&!#3i$!#b2,7!#b2%7!#b2;7U!#41%!#b207Y!#5|2XQ7U!#5|/S`S7d!tz$SQ7bg01UA!#5|,!#b2&Vb!#D^B!#5t-!#b2%7f!ti$!#cu%7!#b2&7!#b227!#b2+7!#b2=7!#b2,7!#b2%7hQ7!#b2+7f!{IaQ1ofX!{L~!{L8!zw,i!zw$!yI%!#b^57!#b^'7!#b^D!ss&6O3S7k!#5t;!#b25W!#5t%!#b28!tr'f0Q!tS%Q7!#\X0!sy,S7!#b2,7!#b262;!#5t<iQ34!~X%!t-;Q3uQ35Q3vQ2:O1S7!#b2,7!#b2336!#5t-oO2S7!#b20!sG$!yQbY!yQ~!yQBq!vM:!y'2q!y',r!y'<s!#5w:k!t+;!%UE5`!#5w+1`!}b&t!#5w%k!tZ$kQ7t!{T'!#b56c!#5V+!%V/&7!#b$;7!#b$%7!#b$07!#b$27kQ7!#b$0XCS7w!tY$SQ7ug01Yd!#5V,!#b$&[E!#5V1]!tD$!#aS%7!$Dc&1\!#5111]!#51+!$Dc=1\!#51+1\!uc$Q7!#aP+1]!z[dQ1ofZ!z^~!z^@!z4,yQ1a!xc'y!#594!&&-%O2S7z!#59@!sp%!z~8{!#5'4Y!#5'%|!#3s8!td&f0Q!tE%!sy2Q!sy,S7}!#5',}!#5'-g01\fS7~!#RhByQ1a!}a$!t3<g01]C!zl$sO2Q3TQ3s!sx$g01^L!t,+6Q7|g01_SS80fYO1O6!vt$r!ua$g01`^S81fYg01b1S82g01bQQ16Q15O1S83Q1<O2S84g01c1S85Q!s9$!wp&4Q82Q84Q!s=+!x7%!s=5!xV$!s=5!xu$!s=5!y<$!s=5!y[$!s=5!yz$!s=5!zA$!s=5!z`$!s=5!{#$!s=5!{F$!s=5!{e$!s=5!|+$!s=5!|K$!s=5!|j$!s=4!}1%!w5$QQ84O1O3S86O3S87O3S88O3S89O3S8:O3S8;O3S8<O3S8=O3S8>O3S8?O3S8@O3S8AO3S8BO3S8CO3S8DO3S8EQ3nQ3^O4O6Q7xf0O6!#3n$O7Q7p!s5,!ye&7o!y:$d1S8FQ3RQ7oQ2;!#B~&~!s5%O2O2!su%mQ80fW!yy+_!}o%81fWQ8D!tF/g!tF1]!tF5\O2Q!tA&\Q25!tA-\!#MD%!sp%ZQ80fU!tA+K!tA+UQ8C!tA/T!tA1I!tA5H!tA,HQ1c!tA-H!}_&!sp%FQ80fS!tA+7!tA+SQ8B!tA/@!tA15!tA54!tA,4Q1N!tA-4!#mN%!sp%2Q80fQ!tA'6r!tA+QQ8A!tA-6{!tA06!x?56o!tA+6oQ1P!tA,!s5$!tA+6!x:$O!tA+]!tA+OQ8@!tA/!x:16[!tA5Z!tA,ZQ1K!tA-Z!$5`%!sp%XQ80fM!tA+H!tA+MQ8?!tA/R!tA1F!tA5E!tA,EQ1D!tA-E!$Em%!sp%CQ80fK!tA+4!tA+KQ8>!tA/=!tA12!tA51!tA,1Q1p!tA-1!$Ur%!sp$5~Q80fI!tA'5o!tA+IQ8=!tA-5!}S15m!tA45l!tA+5lQ2r!tA,!s5$!tA,jQ80fG!tA+Y!tA+GQ8<!tA/d!tA1W!tA5V!tA,VQ2j!tA-V!$v4%!sp%TQ80fE!tA+C!tA+EQ8;!tA/N!tA1A!tA5@!tA,@Q2M!tA-@!%-I%!sp%>Q80fC!tA'4~!tA+CQ8:!tA/8!tA04|!tA44{!tA+4{Q2G!tA,!s5$!tA+4yQ80fA!tA+j!tA+AQ89!tA-4s!tA1h!tA5g!tA,gQ2B!tA-g!%NS%!sp%eQ80f?!tA+U!tA+?Q88!tA/_!tA1S!tA5R!tA,RQ3Z!tA-!%^`&!sp%PQ80f=!tA+@!tA+=Q87!tA/J!tA1>!tA5=!tA,=Q4<!tA-=Q!%nr$!sp%:Q80f;!tA'3z!tA+;Q86!tA/4!tA03y!tA4!%}H'!tF&!&%F-!&%d'Q7~!s?3!tZ+1@f9!tM&0f9!ta$3k!tD19!&;%3qO2S8G!#Q|,x!s~/S8HO3S8I!s]320O2S8J!s]0!v4%S8KO3S8L!sX46O2S8M!sX0!x%%S8NO3S8O!sX4<O2S8P!sX0!yv%S8QO3S8R!sX4CO2S8S!sX1!{k$S8TO3S8U!sX4HO2S8V!sX1!}`$S8WO3S8X!sX4NO2S8Y!sX1j!sX%ZO3S8[!sX4SO2S8\!sX1r!sX%]O3S8^!sX4[O2S8_!w[1p!sX%`O3S8a!sX4`O2S8b!sX1D!sX%cO3S8d!sX4fO2S8e!sX1K!sX%fO3S8g!sX4kO2S8h!sX1P!sX%iO3S8j!sX4sO2S8k!sX1N!sX%lO3S8m!sX4xO2S8n!sX1c!sX%oO3S8p!sX4~O2S8q!v|15!sX%rO3S8s!sU034O2S8t!sU1;!sU%uO3S8vO2S8wO2S8!tY$yO2S8zO2S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2Q3LQ39Q8IQ9!#Nv'!&0I$?Q1<f0Q8H!#O=+\Q1<Q8HO2Q8Gg01e<S96f8!#H@3aQ1dO4Q8EO3S97!#HP$Q3\Q3Og01fNO2S98!s6$]g01fnS99!tE%O2O2O6O6!t_$LQ94!t_&!%{2%!t_'K!t_3KO2Q8JQ!tZ$97!#J#$Q!t1'Q!t+%23!t+0OQ9!$2z&!%mF%!t+'N!t+3NO2Q8M!t+,6Q28!t+48!t+0RQ92!t+'@!t+0Q!t+3QO2Q8P!t+,!sX$!t+3@!t+0UQ91!t+'E!t+0T!t+3TO2Q8S!t+,CQ2E!t+4E!t+0XQ9!$qD&!%D:%!t+'W!t+3WO2Q8V!t+,HQ2K!t+4K!t+0[Q8~!t+'P!t+0Z!t+3ZO2Q8Y!t+,NQ2P!t+4P!t+0^Q8!#Uq&!%$R%!t+']!t+3]O2Q8\!t+,SQ2X!t+4X!t+0aQ8|!t+']!t+0`!t+3`O2Q8_!t+,[Q2]!t+4]!t+0dQ8{!t+'c!t+0c!t+3cO2Q8b!t+,`Q2c!t+4c!t+0gQ8!%Z&&!$WF%!t+'f!t+3fO2Q8e!t+,fQ2h!t+4h!t+0jQ8y!t+'o!t+0i!t+3iO2Q8h!t+,kQ2o!t+4o!t+0mQ8x!t+'u!t+0l!t+3lO2Q8k!t+,sQ2u!t+4u!t+0pQ8w!t+'{!t+0o!t+3oO2Q8n!t+,xQ2{!t+4{!t+0sQ8v!#]O&1!t+0r!t+3rO2Q8q!t+,~Q31!t+331!t+,!s{%6!s{0u!s{3uO2Q8t!s{+34Q36!s{46!s{'O4!s$?Q39Q3=Q3K!#8v&d!tJ/1d!tJ21dO2Q3<!tJ+1aQ1d!tJ31d!vM/3?Q3J!t+'@f!&Y-%9:!t60!zo+S9!&6u'hQ9;!tE'hO2Q9:f3O6Q3>Q81!tL&e!#Fa&39Q3AQ3I!t60gO2S9<!t60h!t6,=!sR'jQ9=!t6'jO2Q9<f2O6Q3@!t6,g!t6/CQ3H!t60iO2S9>!t60j!t6,!%Us'lQ9?!t6'lO2Q9>f1O6Q3B!t6,i!t6/FQ3G!t60kO2S9!#9q/1!#s#+9A!yT'EQ9A!t6&3EO2Q9@f0O6Q3D!t6,k!t6&g01gPS9B!&\@%!x>+!s7'2!ys'!s7&2|!{%'!s7'v!|@'!s7'p!}W'!s7'!$Yf%!s7,d!#4,&!s7'^!#5D&!s7'Y!#6[&!s7'Q!#7r&!s7'L!#91&!s7'F!#:H&!s7'A!#;_&!s7'9!#<v&!s7'4!#>5&!s7&1~!#?L&!s7%f8!#@t$g01h\!s8$O2g01iiS9!%gf$!&[7'1k?O2S9DO3O7Q9CQ20Q1nQ!s6-6!s62<!s62C!s62H!s62N!s62S!s62[!s62`!s62f!s62k!s62s!s62x!s62~!s6134!s611a!s6,!#3c0MeO4O4i263R1!zh%6i273R14!s3$7i283R1!&\F$8i293R1!&\G$9i2:1B!s1$:i2;1A!s1$;i2<1c!s1$<i2=1p!s1$=i2>4regs!s4$>o").
Qed.

  (* ===================================================================== *)
  (** **        : the NMAX block loop                                         *)
  (* ===================================================================== *)

  Section BLK.
    Variable spv : Z.
    Hypothesis Hspv : 0 <= spv /\ spv + 24 <= two64.
    Hypothesis Hs16 : rdn USEGS m (Z_to_bv 64 (spv + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)).
    Hypothesis Hs8 : rdn USEGS m (Z_to_bv 64 (spv + 8)) 8 = Some (W8 (Z_to_bv 64 5552)).

    Lemma ublk_loop : forall (c : nat) regs (i : nat) (ab : Z * Z) (rem : Z),
      CK16 regs -> getr regs 2 = Z_to_bv 64 spv ->
      getr regs 23 = Z_to_bv 64 AMAGICv -> getr regs 24 = Z_to_bv 64 65521 ->
      getr regs 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat i) -> getr regs 12 = Z_to_bv 64 rem ->
      getr regs 14 = Z_to_bv 64 (fst (adler_blocks i ab PL)) ->
      getr regs 13 = Z_to_bv 64 (snd (adler_blocks i ab PL)) ->
      0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 ->
      rem = len0 - 5552 * Z.of_nat i -> 5552 * Z.of_nat (S c) <= rem < 5552 * Z.of_nat (S c) + 5552 ->
      exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1b0)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x318)) : word) m rom)
        /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks (i + S c) ab PL))
        /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks (i + S c) ab PL))
        /\ getr r 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (i + S c))
        /\ getr r 12 = Z_to_bv 64 (rem - 5552 * Z.of_nat (S c))
        /\ lkeeps ULK regs r.
    Proof.
      induction c as [|c IH]; intros regs i ab rem HCK R2 R23 R24 R11 R12 R14 R13 Hab1 Hab2 Hrem Hc; ck16 HCK.
      - (* last block *)
        set (q := adr0 + 5552 * Z.of_nat i) in *.
        set (ab1 := adler_blocks i ab PL) in *.
        pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
        rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
        (* head:         ->         *)
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom)
                 (fun r => getr r 26 = Z_to_bv 64 (q + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                           /\ getr r 27 = Z_to_bv 64 (two64 - Z.of_nat 347)
                           /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                           /\ getr r 11 = Z_to_bv 64 (q + 5552)
                           /\ getr r 2 = Z_to_bv 64 spv /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                           /\ CK16 r
                           /\ lkeeps ULK regs r)).
        { eexists. split.
          - stepz F_adler32_z_x1b0 D_adler32_z_x1b0.
            ld_slot F_adler32_z_x1b4 D_adler32_z_x1b4 (Z_to_bv 64 NEG5552 : word) Hs16.
            stepz F_adler32_z_x1b8 D_adler32_z_x1b8.
            match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
              replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
                by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
            ld_slot F_adler32_z_x1bc D_adler32_z_x1bc (Z_to_bv 64 5552 : word) Hs8.
            stepz F_adler32_z_x1c0 D_adler32_z_x1c0.
            stepz F_adler32_z_x1c4 D_adler32_z_x1c4. negz.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. unfold CK16, NEG. post. }
        cbv beta. intros r1 (S26 & S14 & S13 & S27 & S12 & S11 & S2 & S23 & S24 & HCK1 & K1).
        destruct (ub16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 HCK1 S26 S14 S13 S27 ltac:(lia) ltac:(lia) ltac:(lia))
          as (r2 & M2 & A2 & B2 & C2 & K2).
        change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
        pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                      ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
        destruct (ubmod_run m rom r2 _ _ (rem - 5552) A2 B2
                    ltac:(kept K2 S23 (23%bv : reg)) ltac:(kept K2 S24 (24%bv : reg)) ltac:(kept K2 S12 (12%bv : reg))
                    HA HB ltac:(lia))
          as (r3 & M3 & A3 & B3 & T3 & U3 & K3).
        assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S12).
        assert (E11 : getr r3 11 = Z_to_bv 64 (q + 5552)) by (rewrite (K3 (11%bv : reg)), (K2 (11%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S11).
        assert (Hsh : Z.shiftr (rem - 5552) 4 < 347).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
        assert (Hsh0 : 0 <= Z.shiftr (rem - 5552) 4) by (apply Z.shiftr_nonneg; lia).
        eexists. split; [|split; [|split; [|split; [|split]]]].
        + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          stepb_ft F_adler32_z_x314 D_adler32_z_x314 ltac:(condZ).
          apply mst_refl.
        + gres. rewrite A3. replace (i + 1)%nat with (S i) by lia.
          rewrite (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
        + gres. rewrite B3. replace (i + 1)%nat with (S i) by lia.
          rewrite (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity.
        + gres. rewrite E11. zbv.
        + gres. rewrite E12. zbv.
        + eapply lkeeps_trans; [exact K1|].
          intros x Hx. rewrite (K3 x), (K2 x); [reflexivity| |]; revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto]).
      - (* one more block after this one *)
        set (q := adr0 + 5552 * Z.of_nat i) in *.
        set (ab1 := adler_blocks i ab PL) in *.
        pose proof (adler_blocks_bound16 i (fst ab) (snd ab) PL Hab1 Hab2) as Hb16.
        rewrite <- surjective_pairing in Hb16. fold ab1 in Hb16. destruct Hb16 as [HbA HbB].
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x1c8)) : word) m rom)
                 (fun r => getr r 26 = Z_to_bv 64 (q + Z.of_nat 0)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS q 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS q 0)))
                           /\ getr r 27 = Z_to_bv 64 (two64 - Z.of_nat 347)
                           /\ getr r 12 = Z_to_bv 64 (rem - 5552)
                           /\ getr r 11 = Z_to_bv 64 (q + 5552)
                           /\ getr r 2 = Z_to_bv 64 spv /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                           /\ CK16 r
                           /\ lkeeps ULK regs r)).
        { eexists. split.
          - stepz F_adler32_z_x1b0 D_adler32_z_x1b0.
            ld_slot F_adler32_z_x1b4 D_adler32_z_x1b4 (Z_to_bv 64 NEG5552 : word) Hs16.
            stepz F_adler32_z_x1b8 D_adler32_z_x1b8.
            match goal with |- context [Z_to_bv 64 (rem + NEG5552)] =>
              replace (Z_to_bv 64 (rem + NEG5552)) with (Z_to_bv 64 (rem - 5552) : word)
                by (apply zv_eq; unfold NEG5552; rewrite <- (Z.mod_add _ 1) by lia; f_equal; lia) end.
            ld_slot F_adler32_z_x1bc D_adler32_z_x1bc (Z_to_bv 64 5552 : word) Hs8.
            stepz F_adler32_z_x1c0 D_adler32_z_x1c0.
            stepz F_adler32_z_x1c4 D_adler32_z_x1c4. negz.
            apply mst_refl.
          - rewrite adler_fold_bytes_0. unfold CK16, NEG. post. }
        cbv beta. intros r1 (S26 & S14 & S13 & S27 & S12 & S11 & S2 & S23 & S24 & HCK1 & K1).
        destruct (ub16_loop m rom adr0 len0 Hrd Hnw Ha0 346 r1 ab1 q 0 HCK1 S26 S14 S13 S27 ltac:(lia) ltac:(lia) ltac:(lia))
          as (r2 & M2 & A2 & B2 & C2 & K2).
        change (0 + 16 * 347)%nat with (Z.to_nat NMAX) in A2, B2.
        pose proof (sums_range64' ab1 (BS q (Z.to_nat NMAX)) HbA HbB (bytes_at_bytes _ _ _ _)
                      ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [HA HB].
        destruct (ubmod_run m rom r2 _ _ (rem - 5552) A2 B2
                    ltac:(kept K2 S23 (23%bv : reg)) ltac:(kept K2 S24 (24%bv : reg)) ltac:(kept K2 S12 (12%bv : reg))
                    HA HB ltac:(lia))
          as (r3 & M3 & A3 & B3 & T3 & U3 & K3).
        assert (K13 : lkeeps ULK regs r3).
        { eapply lkeeps_trans; [exact K1|].
          intros x Hx. rewrite (K3 x), (K2 x); [reflexivity| |]; revert Hx; cbv; (first [solve [liafast_keep_section; tauto] | tauto]). }
        assert (E12 : getr r3 12 = Z_to_bv 64 (rem - 5552)) by (rewrite (K3 (12%bv : reg)), (K2 (12%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])); exact S12).
        assert (E11 : getr r3 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat (S i))).
        { rewrite (K3 (11%bv : reg)), (K2 (11%bv : reg)) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto])). rewrite S11. zbv. }
        assert (HCK3 : CK16 r3).
        { apply (CK16_kept ULE r2 r3); [| exact K3 | exact CKR_ULE].
          apply (CK16_kept ULB r1 r2); [exact HCK1 | exact K2 | exact CKR_ULB']. }
        assert (Hsh : 347 <= Z.shiftr (rem - 5552) 4).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
        assert (Hsh2 : Z.shiftr (rem - 5552) 4 < two64).
        { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
        assert (A3' : getr r3 14 = Z_to_bv 64 (fst (adler_blocks (S i) ab PL))).
        { rewrite A3, (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
        assert (B3' : getr r3 13 = Z_to_bv 64 (snd (adler_blocks (S i) ab PL))).
        { rewrite B3, (adler_blocks_bytes_S USEGS m i ab adr0 (Z.to_nat len0)) by lia. reflexivity. }
        destruct (IH r3 (S i) ab (rem - 5552) HCK3
                    ltac:(kept K13 R2 (2%bv : reg)) ltac:(kept K13 R23 (23%bv : reg)) ltac:(kept K13 R24 (24%bv : reg))
                    E11 E12 A3' B3' Hab1 Hab2 ltac:(lia) ltac:(lia))
          as (r4 & M4 & A4 & B4 & C4 & T4 & K4).
        eexists. split; [|split; [|split; [|split; [|split]]]].
        + eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3|].
          stepb_tk F_adler32_z_x314 D_adler32_z_x314 ltac:(condZ).
          exact M4.
        + rewrite A4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
        + rewrite B4. replace (i + S (S c))%nat with (S i + S c)%nat by lia. reflexivity.
        + rewrite C4. zbv.
        + rewrite T4. zbv.
        + eapply lkeeps_trans; [exact K13 | exact K4].
    Qed.
  End BLK.

  (* ===================================================================== *)
  (** **         /        : the tail (0..15 bytes) and the final reduction    *)
  (* ===================================================================== *)

  (** from        : [rest] > 0 bytes one at a time (count in a2), then [%=], combine *)
  Lemma utail8_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 11 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 < rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x480)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps UKP regs r.
  Proof.
    intros regs ab q n rest R11 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x484)) : word) m rom)
             (fun r => getr r 10 = Z_to_bv 64 (NEG 1)
                       /\ getr r 11 = Z_to_bv 64 (q + Z.of_nat n)
                       /\ getr r 12 = Z_to_bv 64 (Z.of_nat (S (Z.to_nat (rest - 1))))
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n)))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - stepz F_adler32_z_x480 D_adler32_z_x480. negz. apply mst_refl.
      - unfold NEG. post. }
    cbv beta. intros r1 (S10 & S11 & S12 & S14 & S13 & K1).
    destruct (utb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (rest - 1)) r1 ab q n S10 S11 S12 S14 S13 Hq ltac:(lia))
      as (r2 & M2 & A2 & B2 & K2).
    pose proof (sums_range64' ab (BS q (n + S (Z.to_nat (rest - 1)))) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
    destruct (utmod_run m rom Himg r2 _ _ A2 B2 HA HB) as (r3 & M3 & A3 & B3 & K3).
    destruct (ucomb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
    exists r4. split; [|split].
    - eapply msteps_trans; [exact M2|]. eapply msteps_trans; [exact M3 | exact M4].
    - rewrite V4. replace (n + Z.to_nat rest)%nat with (n + S (Z.to_nat (rest - 1)))%nat by lia. reflexivity.
    - kp_chain.
  Qed.

  (** from         (exit of the DO16 loop; cursor in s6): [rest] in [0,16) *)
  Lemma utail_run : forall regs (ab : Z * Z) (q : Z) (n : nat) (rest : Z),
    getr regs 22 = Z_to_bv 64 (q + Z.of_nat n) -> getr regs 12 = Z_to_bv 64 rest ->
    getr regs 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n))) ->
    getr regs 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) ->
    0 <= rest < 16 -> adr0 <= q -> q + Z.of_nat n + rest <= adr0 + len0 ->
    0 <= fst ab <= 65535 -> 0 <= snd ab <= 65535 -> Z.of_nat n + rest <= NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x478)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (Z.lor ((snd (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE) * 2 ^ 16)
                                      (fst (adler_fold ab (BS q (n + Z.to_nat rest))) mod BASE))
      /\ lkeeps UKP regs r.
  Proof.
    intros regs ab q n rest R22 R12 R14 R13 Hrest Hq Hfit Hab1 Hab2 Hn.
    destruct (Z.eq_dec rest 0) as [-> | Hne].
    - pose proof (sums_range64' ab (BS q n) Hab1 Hab2 (bytes_at_bytes _ _ _ _)
                    ltac:(rewrite Zlen_bytes_at; lia)) as [HA HB].
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x4a0)) : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_x478 D_adler32_z_x478.
          stepb_tk F_adler32_z_x47c D_adler32_z_x47c ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (utmod_run m rom Himg r1 _ _ S14 S13 HA HB) as (r3 & M3 & A3 & B3 & K3).
      destruct (ucomb_run m rom r3 _ _ A3 B3) as (r4 & M4 & V4 & K4).
      exists r4. split; [|split].
      + eapply msteps_trans; [exact M3 | exact M4].
      + rewrite V4. replace (n + Z.to_nat 0)%nat with n by lia. reflexivity.
      + kp_chain.
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x480)) : word) m rom)
               (fun r => getr r 11 = Z_to_bv 64 (q + Z.of_nat n)
                         /\ getr r 12 = Z_to_bv 64 rest
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS q n)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS q n))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_x478 D_adler32_z_x478.
          stepb_ft F_adler32_z_x47c D_adler32_z_x47c ltac:(condZ). apply mst_refl.
        - post. }
      cbv beta. intros r1 (S11 & S12 & S14 & S13 & K1).
      destruct (utail8_run r1 ab q n rest S11 S12 S14 S13 ltac:(lia) Hq Hfit Hab1 Hab2 Hn) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
  Qed.

  (* ===================================================================== *)
  (** ** the body paths from errmsgidx+0x1c                                          *)
  (* ===================================================================== *)

  (** [len < 16], [len <> 1]: byte loop, short reduction, to the epilogue *)
  Lemma ushort_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 < 16 -> len0 <> 1 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 H16 H1.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    rewrite <- (adler_short_exit a PL) by (rewrite Zlen_bytes_at; lia). cbv zeta.
    pose proof (short_a_range (lo16 a) (hi16 a) PL Hlo (bytes_at_bytes _ _ _ _) ltac:(rewrite Zlen_bytes_at; lia)) as HA.
    pose proof (sums_range64 (lo16 a) (hi16 a) PL Hlo Hhi (bytes_at_bytes _ _ _ _)
                  ltac:(rewrite Zlen_bytes_at; unfold NMAX; lia)) as [_ HB].
    set (ab := (lo16 a, hi16 a)) in *.
    destruct (Z.eq_dec len0 0) as [Hz | Hnz].
    - (* len = 0: no byte at all *)
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xe8)) : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst (adler_fold ab PL))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab PL)) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_xa4 D_adler32_z_xa4.
          stepb_ft F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
          stepb_tk F_adler32_z_xac D_adler32_z_xac ltac:(condZ).
          apply mst_refl.
        - rewrite Hz. change (Z.to_nat 0) with 0%nat. rewrite adler_fold_bytes_0. subst ab. post. }
      cbv beta. intros r1 (S14 & S13 & K1).
      destruct (usmod_run m rom Himg r1 _ _ S14 S13 ltac:(lia) HB) as (r2 & M2 & V2 & K2).
      exists r2. split; [exact M2 | split; [exact V2 | kp_chain]].
    - eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0xcc)) : word) m rom)
               (fun r => getr r 12 = Z_to_bv 64 (NEG 1)
                         /\ getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                         /\ getr r 10 = Z_to_bv 64 (adr0 + Z.of_nat 0 + Z.of_nat (S (Z.to_nat (len0 - 1))))
                         /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                         /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0))) /\ lkeeps UKP regs r)).
      { eexists. split.
        - stepz F_adler32_z_xa4 D_adler32_z_xa4.
          stepb_ft F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
          stepb_ft F_adler32_z_xac D_adler32_z_xac ltac:(condZ).
          stepz F_adler32_z_xb0 D_adler32_z_xb0. rewrite (zv_not adr0) by lia.
          stepz F_adler32_z_xb4 D_adler32_z_xb4.
          stepb_ft F_adler32_z_xb8 D_adler32_z_xb8 ltac:(condZ).
          stepz F_adler32_z_xbc D_adler32_z_xbc.
          stepz F_adler32_z_xc0 D_adler32_z_xc0.
          stepz F_adler32_z_xc4 D_adler32_z_xc4.
          stepz F_adler32_z_xc8 D_adler32_z_xc8. negz.
          apply mst_refl.
        - rewrite adler_fold_bytes_0. subst ab. unfold NEG. post. }
      cbv beta. intros r1 (S12 & S11 & S10 & S14 & S13 & K1).
      destruct (usb_loop m rom adr0 len0 Hrd Hnw Ha0 (Z.to_nat (len0 - 1)) r1 ab adr0 0 S12 S11 S10 S14 S13 ltac:(lia) ltac:(lia))
        as (r2 & M2 & A2 & B2 & K2).
      replace (0 + S (Z.to_nat (len0 - 1)))%nat with (Z.to_nat len0) in A2, B2 by lia.
      destruct (usmod_run m rom Himg r2 _ _ A2 B2 ltac:(lia) HB) as (r3 & M3 & V3 & K3).
      exists r3. split; [|split].
      + eapply msteps_trans; [exact M2 | exact M3].
      + exact V3.
      + kp_chain.
  Qed.

  (** [16 <= len < NMAX]: check literals, DO16 loop, tail, to the epilogue *)
  Lemma umid_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    16 <= len0 < NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    assert (Hnil : PL <> []).
    { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
    rewrite <- (adler_long_exit_cons a PL PL); cycle 1.
    { rewrite Zlen_bytes_at. lia. }
    { rewrite Zlen_bytes_at. replace (Z.of_nat (Z.to_nat len0) / NMAX) with 0 by (unfold NMAX; symmetry; apply Z.div_small; lia).
      reflexivity. }
    { exact Hnil. }
    cbv zeta. rewrite Zlen_bytes_at.
    replace (Z.of_nat (Z.to_nat len0) / NMAX) with 0 by (unfold NMAX; symmetry; apply Z.div_small; lia).
    change (Z.to_nat 0) with 0%nat. rewrite adler_blocks_0.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 16 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 16 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 16) by (apply Z.div_le_lower_bound; lia).
    set (k := Z.to_nat (len0 / 16 - 1)).
    assert (Hk : Z.of_nat (S k) = len0 / 16) by (subst k; lia).
    assert (Hsh : Z.shiftr len0 4 < 347).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
    assert (Hsh0 : 0 <= Z.shiftr len0 4) by (apply Z.shiftr_nonneg; lia).
    (* errmsgidx+0x1c ->         *)
    eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x324)) : word) m rom)
             (fun r => getr r 11 = Z_to_bv 64 (adr0 + Z.of_nat 0)
                       /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + len0 mod 16)
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab (BS adr0 0)))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab (BS adr0 0)))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - stepz F_adler32_z_xa4 D_adler32_z_xa4.
        stepb_tk F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
        stepi F_adler32_z_x13c D_adler32_z_x13c; znorm. rewrite (zv_srli len0 4) by lia.
        stepz F_adler32_z_x140 D_adler32_z_x140.
        stepb_tk F_adler32_z_x144 D_adler32_z_x144 ltac:(condZ).
        apply mst_refl.
      - rewrite adler_fold_bytes_0. subst ab. post. }
    cbv beta. intros r0 (T11 & T12 & T14 & T13 & K0).
    destruct (uck_run r0 _ _ _ _ T11 T12 T14 T13) as (r1 & M1 & HCK1 & S21 & S11 & S12 & S14 & S13 & K1).
    destruct (ud16_loop m rom adr0 len0 Hrd Hnw Ha0 k r1 ab adr0 0 (len0 mod 16) HCK1 S11 S14 S13 S12 S21
                ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & M2 & A2 & B2 & C2 & D2 & N2 & E2 & K2).
    destruct (utail_run r2 ab adr0 (0 + 16 * S k) (len0 mod 16)
                ltac:(rewrite D2; zbv) N2 A2 B2 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(unfold NMAX; lia))
      as (r3 & M3 & V3 & K3).
    exists r3. split; [|split].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite V3. replace (0 + 16 * S k + Z.to_nat (len0 mod 16))%nat with (Z.to_nat len0) by lia. reflexivity.
    - kp_chain.
  Qed.

  (** the body for any [len < NMAX], [len <> 1] *)
  Theorem ubody_run : forall regs (a : Z),
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    len0 <> 1 -> len0 < NMAX ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a R11 R12 R14 R13 H1 Hn.
    destruct (Z.lt_ge_cases len0 16) as [Hs | Hl].
    - exact (ushort_run regs a R11 R12 R14 R13 Hs H1).
    - exact (umid_run regs a R11 R12 R14 R13 ltac:(lia)).
  Qed.

  (* ===================================================================== *)
  (** ** the long path: [NMAX <= len]                                         *)
  (* ===================================================================== *)

  (** errmsgidx+0x1c ->        : tests, the check literals, [s5 = -5552], [s6 = 0x1000],
      [s7] = the auipc base of the AMAGIC load *)
  Lemma ulong_head : forall regs,
    getr regs 12 = Z_to_bv 64 len0 -> NMAX <= len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0xa4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x198)) : word) m rom)
      /\ CK16 r /\ getr r 21 = Z_to_bv 64 NEG5552 /\ getr r 22 = Z_to_bv 64 4096 /\ getr r 23 = Z_to_bv 64 AddrU.p_adler32_z__190
      /\ lkeeps ULH1 regs r.
  Proof.
    intros regs R12 Hlen. unfold NMAX in Hlen.
    assert (Hsh : 347 <= Z.shiftr len0 4).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_le_lower_bound; lia. }
    assert (Hsh2 : Z.shiftr len0 4 < two64).
    { rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 4) with 16. apply Z.div_lt_upper_bound; lia. }
    eexists. split.
    - stepz F_adler32_z_xa4 D_adler32_z_xa4.
      stepb_tk F_adler32_z_xa8 D_adler32_z_xa8 ltac:(condZ).
      stepi F_adler32_z_x13c D_adler32_z_x13c; znorm. rewrite (zv_srli len0 4) by lia.
      stepz F_adler32_z_x140 D_adler32_z_x140.
      stepb_ft F_adler32_z_x144 D_adler32_z_x144 ltac:(condZ).
      stepz F_adler32_z_x148 D_adler32_z_x148.
      stepz F_adler32_z_x14c D_adler32_z_x14c.
      stepz F_adler32_z_x150 D_adler32_z_x150. negz.
      stepz F_adler32_z_x154 D_adler32_z_x154. negz.
      stepz F_adler32_z_x158 D_adler32_z_x158. negz.
      stepz F_adler32_z_x15c D_adler32_z_x15c. negz.
      stepz F_adler32_z_x160 D_adler32_z_x160. negz.
      stepz F_adler32_z_x164 D_adler32_z_x164. negz.
      stepz F_adler32_z_x168 D_adler32_z_x168. negz.
      stepz F_adler32_z_x16c D_adler32_z_x16c. negz.
      stepz F_adler32_z_x170 D_adler32_z_x170. negz.
      stepz F_adler32_z_x174 D_adler32_z_x174. negz.
      stepz F_adler32_z_x178 D_adler32_z_x178. negz.
      stepz F_adler32_z_x17c D_adler32_z_x17c. negz.
      stepz F_adler32_z_x180 D_adler32_z_x180. negz.
      stepz F_adler32_z_x184 D_adler32_z_x184. negz.
      stepz F_adler32_z_x188 D_adler32_z_x188. negz.
      stepz F_adler32_z_x18c D_adler32_z_x18c. negz.
      step_auipc F_adler32_z_x190 D_adler32_z_x190.
      stepz F_adler32_z_x194 D_adler32_z_x194.
      apply mst_refl.
    - unfold CK16, NEG, NEG5552. post.
  Qed.

  (**         ->         on the block-phase memory: AMAGIC, [s8 = BASE], the
      blocks, then rest = 0 / >= 16 / 1..15 *)
  Lemma ulong_body : forall regs (a spv : Z),
    CK16 regs -> getr regs 2 = Z_to_bv 64 spv ->
    0 <= spv /\ spv + 24 <= two64 ->
    rdn USEGS m (Z_to_bv 64 (spv + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)) ->
    rdn USEGS m (Z_to_bv 64 (spv + 8)) 8 = Some (W8 (Z_to_bv 64 5552)) ->
    getr regs 23 = Z_to_bv 64 AddrU.p_adler32_z__190 ->
    getr regs 11 = Z_to_bv 64 adr0 -> getr regs 12 = Z_to_bv 64 len0 ->
    getr regs 14 = Z_to_bv 64 (lo16 a) -> getr regs 13 = Z_to_bv 64 (hi16 a) ->
    NMAX <= len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x1a4)) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) m rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a PL)
      /\ lkeeps UKP regs r.
  Proof.
    intros regs a spv HCK R2 Hspv Hs16 Hs8 R23 R11 R12 R14 R13 Hlen. unfold NMAX in Hlen.
    ck16 HCK.
    pose proof (lo16_le a) as Hlo. pose proof (hi16_le a) as Hhi.
    set (ab := (lo16 a, hi16 a)).
    pose proof (Z.div_mod len0 5552 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound len0 5552 ltac:(lia)) as Hmb.
    assert (Hq : 1 <= len0 / 5552) by (apply Z.div_le_lower_bound; lia).
    set (nb := len0 / 5552) in *.
    set (c := Z.to_nat (nb - 1)).
    assert (Hc : Z.of_nat (S c) = nb) by (subst c; lia).
    assert (Hnbl : Zlen PL / NMAX = nb) by (rewrite Zlen_bytes_at; unfold NMAX; subst nb; f_equal; lia).
    (*         ->         *)
    eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x1b0)) : word) m rom)
             (fun r => CK16 r /\ getr r 2 = Z_to_bv 64 spv
                       /\ getr r 23 = Z_to_bv 64 AMAGICv /\ getr r 24 = Z_to_bv 64 65521
                       /\ getr r 11 = Z_to_bv 64 (adr0 + 5552 * Z.of_nat 0) /\ getr r 12 = Z_to_bv 64 len0
                       /\ getr r 14 = Z_to_bv 64 (fst (adler_blocks 0 ab PL))
                       /\ getr r 13 = Z_to_bv 64 (snd (adler_blocks 0 ab PL))
                       /\ lkeeps UKP regs r)).
    { eexists. split.
      - ld_amag F_adler32_z_x1a4 D_adler32_z_x1a4.
        stepz F_adler32_z_x1a8 D_adler32_z_x1a8. stepz F_adler32_z_x1ac D_adler32_z_x1ac.
        apply mst_refl.
      - rewrite adler_blocks_0. subst ab. unfold CK16, NEG, AMAGICv. post. }
    cbv beta. intros r1 (HCK1 & S2 & S23 & S24 & S11 & S12 & S14 & S13 & K1).
    destruct (ublk_loop spv Hspv Hs16 Hs8 c r1 0 ab len0 HCK1 S2 S23 S24 S11 S12 S14 S13
                ltac:(subst ab; cbn [fst]; lia) ltac:(subst ab; cbn [snd]; lia) ltac:(lia) ltac:(lia))
      as (r2 & M2 & A2 & B2 & C2 & N2 & K2).
    cbn [Nat.add] in A2, B2, C2.
    set (ab1 := adler_blocks (S c) ab PL) in *.
    pose proof (adler_blocks_bound16 (S c) (lo16 a) (hi16 a) PL Hlo Hhi) as Hb16. fold ab ab1 in Hb16.
    destruct Hb16 as [Hb1 Hb2].
    set (p := adr0 + 5552 * Z.of_nat (S c)) in *.
    set (rem := len0 - 5552 * Z.of_nat (S c)) in *.
    assert (Hrem : 0 <= rem < 5552) by (subst rem; lia).
    replace (len0 - 5552 * Z.of_nat (S c)) with rem in N2 by reflexivity.
    assert (Hrest : skipn (Z.to_nat (NMAX * nb)) PL = BS p (Z.to_nat rem)).
    { rewrite <- Hc. rewrite (adler_rest_bytes USEGS m adr0 (Z.to_nat len0) (S c)) by lia.
      subst p rem. f_equal. unfold NMAX. lia. }
    destruct (Z.eq_dec rem 0) as [Hz | Hnz].
    - (* nothing after the blocks: straight to the combine *)
      rewrite <- (adler_long_exit_nil a PL); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl, Hrest, Hz. reflexivity. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x4e8)) : word) m rom)
               (fun r => getr r 14 = Z_to_bv 64 (fst ab1) /\ getr r 13 = Z_to_bv 64 (snd ab1) /\ lkeeps UKP r1 r)).
      { eexists. split.
        - eapply msteps_trans; [exact M2|].
          stepb_tk F_adler32_z_x318 D_adler32_z_x318 ltac:(condZ). apply mst_refl.
        - postK. }
      cbv beta. intros r3 (T14 & T13 & K3).
      destruct (ucomb_run m rom r3 _ _ T14 T13) as (r4 & M4 & V4 & K4).
      exists r4. split; [exact M4 | split; [exact V4 | kp_chain]].
    - rewrite <- (adler_long_exit_cons a PL (BS p (Z.to_nat rem))); cycle 1.
      { rewrite Zlen_bytes_at. lia. }
      { rewrite Hnbl. exact Hrest. }
      { intros E. apply (f_equal (@length Z)) in E. rewrite bytes_at_length in E. cbn in E. lia. }
      cbv zeta. rewrite Hnbl, <- Hc, Nat2Z.id. fold ab. fold ab1.
      destruct (Z.lt_ge_cases rem 16) as [Hsmall | Hbig].
      + (* 1..15 bytes: to         *)
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x480)) : word) m rom)
                 (fun r => getr r 11 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 rem
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps UKP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_adler32_z_x318 D_adler32_z_x318 ltac:(condZ).
            stepz F_adler32_z_x31c D_adler32_z_x31c.
            stepb_tk F_adler32_z_x320 D_adler32_z_x320 ltac:(condZ).
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T11 & T12 & T14 & T13 & K3).
        destruct (utail8_run r3 ab1 p 0 rem T11 T12 T14 T13 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r4 & M4 & V4 & K4).
        exists r4. split; [exact M4 | split; [rewrite V4; reflexivity | kp_chain]].
      + (* >= 16 bytes: the check literals again, the DO16 loop, the tail *)
        pose proof (Z.div_mod rem 16 ltac:(lia)) as Hdm2. pose proof (Z.mod_pos_bound rem 16 ltac:(lia)) as Hmb2.
        assert (Hq2 : 1 <= rem / 16) by (apply Z.div_le_lower_bound; lia).
        set (k := Z.to_nat (rem / 16 - 1)).
        assert (Hk : Z.of_nat (S k) = rem / 16) by (subst k; lia).
        eapply (runs_trans USEGS _ (fun r => mkst r ((waddr! (AddrU.f_adler32_z + 0x324)) : word) m rom)
                 (fun r => getr r 11 = Z_to_bv 64 (p + Z.of_nat 0)
                           /\ getr r 12 = Z_to_bv 64 (16 * Z.of_nat (S k) + rem mod 16)
                           /\ getr r 14 = Z_to_bv 64 (fst (adler_fold ab1 (BS p 0)))
                           /\ getr r 13 = Z_to_bv 64 (snd (adler_fold ab1 (BS p 0))) /\ lkeeps UKP r1 r)).
        { eexists. split.
          - eapply msteps_trans; [exact M2|].
            stepb_ft F_adler32_z_x318 D_adler32_z_x318 ltac:(condZ).
            stepz F_adler32_z_x31c D_adler32_z_x31c.
            stepb_ft F_adler32_z_x320 D_adler32_z_x320 ltac:(condZ).
            apply mst_refl.
          - rewrite adler_fold_bytes_0. postK. }
        cbv beta. intros r3 (T11 & T12 & T14 & T13 & K3).
        destruct (uck_run r3 _ _ _ _ T11 T12 T14 T13) as (r4 & M4 & HCK4 & S21 & U11 & U12 & U14 & U13 & K4).
        destruct (ud16_loop m rom adr0 len0 Hrd Hnw Ha0 k r4 ab1 p 0 (rem mod 16) HCK4 U11 U14 U13 U12 S21
                    ltac:(lia) ltac:(lia) ltac:(lia)) as (r5 & M5 & A5 & B5 & P5 & D5 & N5 & E5 & K5).
        destruct (utail_run r5 ab1 p (0 + 16 * S k) (rem mod 16)
                    ltac:(rewrite D5; zbv) N5 A5 B5 ltac:(lia) ltac:(lia) ltac:(lia) Hb1 Hb2 ltac:(unfold NMAX; lia))
          as (r6 & M6 & V6 & K6).
        exists r6. split; [|split].
        * eapply msteps_trans; [exact M4|]. eapply msteps_trans; [exact M5 | exact M6].
        * rewrite V6. replace (0 + 16 * S k + Z.to_nat (rem mod 16))%nat with (Z.to_nat rem) by lia. reflexivity.
        * kp_chain.
  Qed.
End UADLB.
End FXG.
