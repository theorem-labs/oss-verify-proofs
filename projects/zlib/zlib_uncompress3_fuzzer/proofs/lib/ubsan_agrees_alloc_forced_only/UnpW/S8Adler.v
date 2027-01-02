(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From LinuxProcessSemantics.LinuxProcessSem Require State Run.  (* a worker (A1) tool *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import SrcO_zlib_zlib_uncompress3_fuzzer_repro.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.CatSim OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SeqExec OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StepTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Hoare OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.WalkTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.StoreOk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.Frame OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.RefMemcpyLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.AgentLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.SumWalkTac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FuzzLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FuzzZ OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FuzzCk OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FuzzMem OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8AdlerBase OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8Adler_code OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8AdlerIface OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.FuzzAdlerLib OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8AdlerA OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.S8AdlerB.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_S8Adler () := KReplay.lz_vm "#$BZI89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6RunCtx!s,&00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH45Logic2eq00C!wAu8PropExec4getrK!u6D!vK>1Z!vD/!u2-4True01!u4v5Hoare6ret_okC!u3@7Z_to_bv!u6@1!u682ex01!w\83and00!{xwCatSim6msteps!{x=?!s<23Run<run_segmentsC:!w;uWorldWSrcO_!sl$!sq:_repro1M?loaded!ta,!#3G|rc_inp!t/}5rc_s!t-~5rc_mb!~E~c4mkst!t/~c3fx!#4Vv<RefMemcpyLib8keeps_cs!u?~c6regupd!t1~c7v_srliw!u=~c6v_slli!t1~!t1$rliK!#5x;1K!#5x~teps02!#<F;4bool!#?:J6bv_eqb!#9A@4BvWf!sIA;bv_unsigned!wA~c6v_add!wA92eq!#:o3!#?U42!tm~c:step!{J&9!t5t4UnpW<S8Adler_code7W_17194!t;~!t;-F!t;&!#=2I>!z$$!sE+8is_ecall!t{~!t{-D!t{%I!#GU>0!sD>Z00!{YA5!|I$C!zH76eq_in!{o~ec9!z$%lli!z#~!z#48!z#~!z#48!y?~!y?48!x788!x7%_r!xyA9bv_!#5R~!#5R$!xa%add!xa~!xa5c!xa~!xa4c!xa~!xa4cC56Stdlib6ZArith6BinInt1Z3ad!}s~!}s+r!}s~!}s5a0!x8~!x83!t;~!t;0D!t;&!wsu7WalkTac>!wr$bne_tk_pc!ww~!ww4!#=m~!#=m2a4K!#E#@2!x?~!x?44!#Oy~4c_eq!~Z=eqb!sC<6modulo!#8z73not!s_<7eqb_neq!w'=list01I4!sg&9micromega:ZM!s1';!s|%!v-$!#_@=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#KT=!uO%1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!}~B1!sxA=!sx0C!y;<4f!w~5!{n%5False!#f;w5FuzzZ<mod_small_64!xiF5!wsI3!sMI5!~B<2le!sB>t!v-|9zc_eq_mod!#;M}@getr_!#[i$s_hit!#4xA!#WF=prod00K!sFA!#TwD1!ud~A!ud0mis!#_`~c4btgt!#@Q~!#@Q$eq!#@Q~!#@Q7f!#P?~!#P?2f!#P?~!#P?2f8!#>c<eqb_eq!x?wSeqExec9!z]$zero!t3~6v_jalr!t0~<!zV$jalr_x0!zT~!zT4!#H#~!#H#2!t;~!t;0!zT%4!#hH~!#hH$1!#:g{7z!#f\$!#H,75proj!#f;v7FuzzLib6lkeep!#87v!#r&/<callee_sav!#[uw!uE'?!#s:&_!uN|!t9':!t0%_!#sDx!t4';!t4&refl!wk~!wk$?not_in_regs_de!#;y~!}y$IfaceFS8_adler32_z_null_stm!#Pb<3pow!sC=mul!#6Q~!#6Q055!#>#~!#>#1!t;~!t;1D!t;~!t;4!ve%!#eD~!#eD1!t;~!t;1!ve%c!#Gh~;!#?0&!#?/~!#?/356!#e%~!#e%1!t;~!t;1D!t;&!#=|z9zv_zext32!#?/~_slli".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 byte_at.

(* [comment removed for export] *)
Definition W8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition M1 (m : word -> option byte) (usp : Z) (s0v s1v s2v : word) : word -> option byte :=
  wbytes (wbytes (wbytes m (Z_to_bv 64 (usp - 8)) (W8 s0v)) (Z_to_bv 64 (usp - 16)) (W8 s1v))
         (Z_to_bv 64 (usp - 24)) (W8 s2v).

Lemma lenW8' : forall v, length (W8 v) = 8%nat.
Proof. intros. apply lenW8. Qed.

Section FRAME.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (m : word -> option byte) (usp : Z) (s0v s1v s2v : word).
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Himg : img_ok m.

  #[local] Abbreviation MM := (M1 m usp s0v s1v s2v).

  Lemma stk_slot : forall m' z, mem_grows m m' -> usp - 32 <= z -> z + 8 <= usp ->
    store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) m' (Z_to_bv 64 z) 8 = true.
  Proof.
    intros m' z Hg Hlo Hhi. eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 32)) _ 32 8);
      [ rewrite u64_lit by lia; change (Z.of_nat 32) with 32; lia | exact Hstk
      | rewrite !u64_lit by lia; lia | rewrite !u64_lit by lia; change (Z.of_nat 8) with 8; change (Z.of_nat 32) with 32; lia ].
  Qed.

  Lemma grows_w : forall m0 (a : word) bs, mem_grows m m0 -> mem_grows m (wbytes m0 a bs).
  Proof. intros. eapply mem_grows_trans; [eassumption | apply wbytes_grows]. Qed.

  Lemma frame_off_ro32 : RO_HI <= usp - 32 \/ usp <= RO_LO.
  Proof.
    destruct (store_ok_off_ro m (usp - 32) 32 Hstk ltac:(lia) ltac:(change (Z.of_nat 32) with 32; lia)
                ltac:(change (Z.of_nat 32) with 32; lia) Himg); change (Z.of_nat 32) with 32 in *; lia.
  Qed.

  Lemma M1_img : img_ok MM.
  Proof.
    pose proof frame_off_ro32 as Hro. unfold M1.
    repeat (apply img_ok_wbytes; [| rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; unfold RO_LO, RO_HI in *; lia
                                  | rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia ]).
    exact Himg.
  Qed.

  Lemma M1_frame : frame_mod m MM [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    unfold M1.
    assert (G : forall m0 z v, frame_mod m m0 [(Z_to_bv 64 (usp - 32), 32%Z)] -> usp - 32 <= z -> z + 8 <= usp ->
                 frame_mod m (wbytes m0 (Z_to_bv 64 z) (W8 v)) [(Z_to_bv 64 (usp - 32), 32%Z)]).
    { intros m0 z v Hf Hlo Hhi. eapply frame_mod_trans_same; [exact Hf|].
      eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8', u64_lit by lia; change (Z.of_nat 8) with 8; lia].
      intros a [Ha _]. split; [|exact I]. rewrite lenW8'. change (Z.of_nat 8) with 8.
      intros Hin. apply Ha. unfold in_rng in *. rewrite !u64_lit in * by lia. lia. }
    apply G; [apply G; [apply G; [apply frame_mod_refl| lia | lia] | lia | lia] | lia | lia].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma M1_readable : forall adr len,
    (forall i, 0 <= i < len -> exists b : byte, rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) MM (Z_to_bv 64 (adr + i)) 1 = Some [b]).
  Proof.
    intros adr len H i Hi. destruct (H i Hi) as [b Hb]. unfold M1.
    edestruct (rdn1_wbytes (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb)) as [b1 Hb1]; [exact Hb|].
    edestruct (rdn1_wbytes (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb)) as [b2 Hb2]; [exact Hb1|].
    edestruct (rdn1_wbytes (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb)) as [b3 Hb3]; [exact Hb2|].
    exists b3. exact Hb3.
  Qed.

  (* [comment removed for export] *)
  Lemma M1_rd_s0 : rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) MM (Z_to_bv 64 (usp - 8)) 8 = Some (W8 s0v).
  Proof.
    unfold M1. rewrite !rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s1 : rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) MM (Z_to_bv 64 (usp - 16)) 8 = Some (W8 s1v).
  Proof.
    unfold M1. rewrite rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s2 : rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) MM (Z_to_bv 64 (usp - 24)) 8 = Some (W8 s2v).
  Proof. unfold M1. apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia. Qed.
End FRAME.

(* [comment removed for export] *)
Definition LPRO : list reg := [1; 3; 4; 5; 6; 7; 8; 9; 11; 12; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LEPI : list reg := [1; 3; 4; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Section RUN.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 32.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_ka := first [ assumption | apply lkeeps_refl | solve_lkeeps ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_ka ].

  (* [comment removed for export] *)
  Ltac sd_z F D az oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := Z_to_bv 64 az);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; rwR; reflexivity
      | oktac ]
    | step_simpl ].

  (* [comment removed for export] *)
  Ltac ld_z F D vv az R :=
    chain_step;
    [ reflexivity
    | eapply step_ld with (v := vv);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with az by lia end; exact R
      | apply bytes_le_to_Z_8 ]
    | step_simpl; gres ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)

  (* [comment removed for export] *)
  (* [comment removed for export] *)
End RUN.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
Theorem s8_adler32_z_null {RCa1 : RunCtx}  : S8_adler32_z_null_stmt.
Proof.
  ltac2:(KReplay.run1z (kr_t_S8Adler ()) [] "#$4tp%1p%2p%3p%4p'2g0000g001Sg002?S10g002]S11g003BS12g003gS13O1O1S14O1S15g004LS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g004oS1>Q!ss&8O1O1O1pB1000S1?Q1?!sL%5QS1@!s1&kS1Af3g007LS1BQ!t^$7oS1C!tI$g008MS1DO3S1EO2f0O3g008if1O1Q!sj$Q1Af5Q!s`$Q1CQ11Q!uN%FO1S1GQ!sa%HO2g00:IS1IQ1;g00:oS1JO2S1KO3!sn,6!sn-!ut%1!uw+LO1S1MO1S1N!s{&OO2Q1K!t_$;MQ1=Q1=g00;gS1Pg00<BS1Qg00=eS1Rg00>^S!w^$A1S1Tf9!uQ$BRS1U!s2&D2S1Vf9O1O4S1Wg00ERS1Xg00G3S1Yf8!ti$;!ti-2!tr-!s%%2!s+'!s/%F!wE%O1S1Z!s1,[O1S1\O1S1]!s;,^!uI&_f7f6O5Q1XQ1Yf0f5!s6%O3Q1P!vE,0!vE1!w5$`O1S1a!sm&bO2Q!w0$Q!x5&O2S1c!vH$HSS1df8f0O2O2O2i201rpB0120g00J<S1eQ!s%'f7!xE1!wH$fO1S1g!t6&hg00K_S1iQ1Af7Q1bO2S1j!sV$9O1S1kO2S1lO3S1m!u%11!xH/n!s,%o!s{&pg00MCS1qQ!sq&!vo%M!vJ'rO2S1sO3S1tQ1bQ1cO3S1uQ!s^$NfS1vQ1sQ!sL%wO3S1xg00PIS1yQ1QQ1RQ1SQ1Tf8O1Q1U!s,%Vf8!xe%z!w?&7Q1_f6f5O5S1{!s:%Q1xf4!s:'|!wW1Q1x!ur&}!t]&~Q1df7Q1xO2S20!{c$PdS21Q1zQ!sx'g00RGS22!zu%RgS23!v@$!vF%gQ1Dg00STS24!s7%O2dO3S2!sH+JQ1DQ!sC&J!sC&6O3f7!x%%25Q!w^+!sW%a!sW-a!sW&7!tj$T7S28!tK-k!sP-k!sP&9!yG$3n010!s#$20001g00TaS2:!|''^!s_';Q1^!s_&!zC%7O1S2<O2S2=!vd%Q1|g00VDS2>Q1>Q1<O1S2?g00V^!s3$O2S2@g00W@!wD$Sf7Q2;f6f5g00XgS2AQ25Q27Q29g00ZTQ2>Q22g00\AS2BQ2AO1!uQ$]AO=g00^nS2CQ16f0O1Q16!#4m$!x0%6f2O1f1f0O3Q1@g00_LS2DQ28f3f2O2!s/%1O2O3S2E!#6J$Q1@Q!sI%2f1!sI%2!|`$!#4z$6f3O1!sA$3!#6z%2FQ2E!sB&4O1!t$$!sB&g00_jf2!tO%f0n20!w$'12!s-%0i212b2!}\$1i222b1!s2$2i231n!s1$3S2GQ!uW42FpB1121!s+$2!s+$3S2Hf0!wf$!#4}11Q!#4?,2I!}C%2JQ2:Q1_Q!x%%K!w+$DQ2IO2!uz+Q1;Q2J!u|$!s1$KO2O3dO4i241HpB2124!|8'!tA$!t&$!y;&2I!y;&LQ2=O3g00`NS2MQ1<Q2J!sY$!}i-:!}i%!s,$Vf:!}i$2N!}U'ef9Q1h!{Z&9!}F%2OQ!{>4O3!{/%f0f8f7!#6j&Q!#5N-!so'2O!{e$S2PO3S2QQ1pQ1q!s<$rO2S2RO3S2S!#42&!sD$vQ2R!sD$O3f6!t-%S2TO3i251b!wp$5Q21Q1W!u+,8!u+,8!u+&U!tE$O3S2VQ2J!#8a-Q22Q1=Q!#30/o!}c-o!vm&WQ26O3S2XQ2VQ1eQ2VQ2WQ1qQ1A!s2$7!wu&0!#7|$2YQ1BQ2YQ1r!ss&!s2$!ss&ZO2S2[!~[5Q2:Q2L!y1&\!tu0!vl+2V!vT'U!vT&]O3!vQ3]!vQ&S2^!#;8&Q!~Z$`j!~Z%!u&$Lf7f6g00bPS2_Q2W!~[$Zg00d=!~[%Q2BQ2_!~V&ejO=Q2GQ!{U;!{X%\O1S2`!{],!#</%2b!uR$J!uR&c!{]'a!{]3b!{],c!{]&!{X7a!{X-!#6x&dQ2\O3Q!{S&b!{S3;!{S%!s,$Vf;!{S%e!v}/f:!yP,:!yP&f!zo&gO3S2h!wA&1AQ2h!sG$Q28Q!xZ1O3O2S2i!{w&9f8!x16!sn'2f!x1&jO3S2k!#<k'2l!x7'j!{b'7!sq%S2mO3!{]%g00gWS2n!ud$O!ud&!uG/!t5'f0Q!t^%Q2b!t_&!sl,Q21Q!~Q+2SQ2b!}{0!|+/27!{j$Q2S!t+$S!s7$:!v'$SQ26!y;$h5S2o!{l$MO1S2p!v8$p!#Ak&!{q'!s7+!x$&q!#;P31!{s&d!yG&r!td&2T!{-%h]!{-'SQ2df8f7g00jCS2s!tu%Q2qg00l0!{--s!{-&m]!{-A1Q!z~/t!z~&u!t]$b!t]&v!z~'t!z~3u!z~,v!z~>t!z~-t!u|&wQ2r!z~,u!z~3<!z~%!s,$Vf<!z~%x!yr2f;!{%,;!{%&y!{%&z!~~&qQ2y!z6&{O3S2|Q1b!x7'|!#AB-O3S2}O2Q2oQ!x86!{O%~!{O&:f9!{O2!s~%!{6$30!{6'{!tG%31O3S32f8!s^%S33!zN,n!#Hb%:Q2}O2S34!{A'!ub-!u&'f0Q!tP%Q2u!tQ&!sq,S3!st+KQ!s2,!#MF%oJ!u[$!zF'O2!t5;f0!t,9!|H$!|}'2lQ2u!~L0!|H&XQ2l!sq$lQ2WQ1v!w+$lQ2WO2Q!#8Q3!{\'w!y}%36!}e+!{\%og!{\'lQ2wf9f8g011MS37Q2W!s%$Zg013:!{\,37!{\%14g!#7dC!#7g$[!{b'!{f$38!xv%39!tg$u!tg&!t0%DQ38!{f239!{f+3:!{f=!s}$!{f&38!{f$Q36!{c+39!{c3=!{c%!s,$Vf=!{c$3;!#?P5<!{f,<!{f%3<!#>;%!{c&3<!zB&=!#;~+S3>!z`&1AQ!s2$O2Q!#7k';f:!{B/!sR+3=!#<U&3?f9!sM%S3@!{122{!uC&!t~/!sj'!#7B+3!sg&Q!sg/1!zM,32Q39!|u032!#EI62!s211Q!#S1+!x@%A!s1,B!wL-B!#44$3C!{O+!z2$16T!{4$x!tO,g018>!#3-&N!#Ab,N!x7%2!#M6$0Q1fO1S3D!tn1!#6Z+3E!sb&3DQ3E!xs&Cg019k!#KB&1;XS3FO2S3Gg01<8!~|,;Q1OO2S3H!s6$@!sT%=eS3If0!x3$?!xl$O2Q3F!#3b2c!sZ+Q3I!y@&OO2f0!sT8K!sT/f0Q1c!sM4!tK$?FS3Jg01?cS3K!#3b&2!s%~!s%u:!y@/!s$~!s$2S3LO2S3MQ3K!#9V'!s9%NO2Q2!#3h$2f0!w<3DQ1J!s+$!wc%Jf0Q!sX$3FO3i261z!sR$6!sR'!t$&!sW-Q1J!xc16Q2D!sG$P!s{,1f0O2S3O!sL$g01@CS3!sE%D!#QH$S3QO1S3R!#R$%!sC+1f0O3S3S!#`f$!ss%2f1O2S3T!tA&1000S3UQ3R!sI,3f2O2S3V!sI-g01@\!tW%!#R-:71y!u8$7i281x!s1$8!uC&3UpB1127!s+$8f0!#;>,g01A=S3Wg01A]S3X!s8$BIS3YQ!s3'iS3ZQ2D!s3$CGS3[!s3+eg01DIS3\!s8'E4S3]g01ESS3^Q3^g01F3S3_g01FSS3`Q!sQ&Q3]Q!sG$Q!sB$G7S3aQ2Dg01GbS3b!xG%O2S3cg01HES3dQ!s<&!#_b'3eO4g01HlS3fO7O6g01IL!t-,_O2S3gg01Inf0f2!#3U'J`S3hO2S3i!#3:'K@f0f2O2Q3hO3dg01Kl!tO%f1O3O4S3ji294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;!#;V%!#?C,3g01LK!x9%f0i2<7__arith!sW$<O3!#;h%3Ng01LhS3k!{m,W!wO$Q!wW&Q!wR&Q!wM,NNS3l!vx7Q!w79Q!w2$Q!vz$O2S3mQ3eO4Q3fO7!sXBeg01OYS3n!wT&!}Y%o!sc&O7Q3gQ3j!vD%!v8%!v/'Pg01P@S3p!#BQ/g01P\S3q!~R0O2f0!v5&2O6Q3MQ3kQ1J!v#CQ!uzYQ3mQ3c!uuIcQ3nQ!ueIQ!u`&JO2Q3q!u5$!uQ2S3rO6Q3IQ1KQ1c!v&$Q8S3s!#Ej06Q3Hf4O6Q1AQ32Q1b!sO$R[S3tf;g01TGS3ug01TgQ16Q15O1S3vQ1!t-$wg01UGS3xQ!s9$Q1pQ31O4Q3uQ3wQ!s=,bQ1cO4S3y!s@4pQ2{!sW6hQ2zO4!wW$wO1S3zO3O3O3S3{O3S3!#Ik%Q3G!}'$?g01UgS3}!#<g$O2O2S3~O6!uJ,O!uJ$VIS40f;Q3|Q1OQ2@O4O6!#F,,g01X6S41Q39Q2oQ3DQ1B!#>u$!#\n'S4!#AE&3B!#F2$43!#E|&B!#E|142!#E|'43!#E|/O@!#BS243!#BSB2Q!#B2,44!#B2+44!#B2$45!#B21YW!#B2+!t-%g01[A!#B2&G!#B2,G!#B2%6!uh&!#B&/!s%8n!#<S946!#BM+46!s}%45g01\nQ3Gg01^[!#B=/HO2S47!#A32AQ3?Q2}O!#60&!#Nt2;!#Nt$48!#BB5H!#BB&!s^+S49!#BE+!s2/!tD2K!t<4!#=V$3MQ3M!#>b1h!#>bA!tQ1!#>04O!sC$Q3Q!#=f&S!s@'T!s]&1000S4:Q3Q!s@'V!s@-g01`H!#=C@=1m!tK$=!s+$3!tQ&4:pB1!s;$1123!#=>%!#5PE!#4dBd!#59-!#4b:!#:R'JO3!#4U'!#:7'MQ!#4^-!wT$s!#58&O6Q47f5O6Q48g01`hS4;f;O1!~A+2}O2Q!~<'2}!~<'!~^&H!sC-1H!~Y5Q41Q43!~T0!{0$!~T'!#Pa&!}/$O3S4!#cB$D!}4$!~T1<!~T,=!~TC=!~T2g01bMS4>f8!#X]0J!#]j,!#s:%4?O2O2!~Q2co!~Q-=!~Q&eW!~Q'!#^^/!s7,!}\&?f8g01gD!}^%i1!}^0EO2S4!#Sb$@Q1<f0f9!|m,A!sQ%f8Q4AQ2>!s1$O2Q4@f7!wI,E!wI/E!wI&O>!sa+1!#Qu03?!#Rr'!#Qb+g01j^!uV$3O2Q!vF$1JO2f6O6O7O7O7!t;$0!#S`$3tf;Q3{!#9Y$!#8y'Q!#8t$2{O2O2O6O6Q3:f0O6!wj&!#bK$K!#>~/lA!#;w34Q4;f:!z='2k!z=+:!#;#6j!#;#8gO4Q!#:w$!zo-2v!t\01AQ2Q!#g'$40f9!sm7P!sm&Q1b!sk+c!uI1K!sz1yQ1~Q20!#Q`21<!#Q/$!#50'>!sE%O2Q1}Q3tf7!uS61w!uS,!#=t61s!us81l!us+!uw$!#=f'!#=N$g01mbQ20g01n=S4Bg01o_S4Cf8Q2^!#5Z&Q4BQ4C!#}F$3Q1d!sC%2!#5w&21L!#}b%g0237S4D!sT&u!u-%Q!s7+!$#w%!s7,m!u0%!s7'f7!u%%g024]!s8$!sz$6DS4EQ1hQ4CQ3iO3O7Q4EQ1p!s6'S4F!s9&b!sI/FO7O4!s$%i2>3R1!#xq$>i2?3R1!#xr$?i2@4Hret!s4$@i2A2R!s@%Ai2B4retw!s4$Bi2C3ro!#87$C!#8=$i2D4regs!s4$Dg0284f0O1ei2E4RCa!sm%Eo").
Qed.

(* [comment removed for export] *)
Lemma wrap_run {RCa1 : RunCtx}  : forall regs m rom (v : Z),
  getr regs 12 = Z_to_bv 64 v -> 0 <= v < two64 ->
  exists r, msteps (LinuxProcessSemantics.LinuxProcessSem.Run.run_segments RSEGS rc_inp rc_sp rc_mb) (mkst regs (0x176a4 : word) m rom) (mkst r (0x172e0 : word) m rom)
    /\ getr r 12 = Z_to_bv 64 (v mod 2 ^ 32)
    /\ r = regupd (regupd regs 12 (Z_to_bv 64 (v * 2 ^ 32))) 12 (Z_to_bv 64 (v mod two32)).
Proof.
  ltac2:(KReplay.run1z (kr_t_S8Adler ()) [] "##Ywp%1p%2p'2g0000g001Sg002?S10g002]S11g003BS12g003gS13O1O1S14O1S15g004LS16Q10Q12!s%4!sR&7O1S18!s2%9O1S1:O1S1;O1S1<O2S1=Q1<g004oS1>Q!ss&!sU$O1pB1000S1?Q1?g00_LS1@g005QS1A!s\%5kS1Bf3g007LS1CQ!tc$7oS1D!tT'1!tW+E!s,%Fg008MS1Gg00STS1HQ15Q1FO2dO3S1IO2g00:IS1JQ1;f0O2O3g00;gS1Kg01P@S1Lg00:oS1Mf1O2g01P\f1Q!t?,!s%~!s%p:!w&%!s$QS1N!sKE!s$D2!w'$;MQ1=!s%$Kg00<BS1Og00=eS1Pg00>^S1Qg00A1S1Rf7O1g00BRS1S!s2&D2S1Tf7O1O4S1Ug00ERS1Vg00G3S1Wf6Q1CQ1;Q!xw0!s//!s++!s//4!to%S1X!u$1S1Y!s3/ZQ1GO3S1[f5f4O5Q1VQ1Wf0!tA42!tA-1!tG1!t/2!t+/\!t+&]!t+%O3Q1KQ!{W$Q1B!t4&5Q1F!sM&^O2Q!zk$g01?cS1_f3g02:0!tV'!{d$!s3$!}4$`O2S1aO2O2S1bO3!t#$=f0g00J<S1cQ1cf6Q1^!sy'2:MS1df3Q!sZ'eO3S1f!sH+Q1_f3!t+$NO1S1gO2O2O3S1hO3O2O2i201rpB0120Q!t'%5!sa-df2!s~+iO3!s{02Q!ss%S1jO3S1kg00PIS1lQ1OQ1PQ1QQ1Rf6O1Q1S!s,%Tf6!x{%m!wV&5Q1[f4f3O5S1n!s:%Q1kQ1]!s;'o!vy1!sC$^O2S1p!tU0a!uJ'q!vK%!sN$kO3S1r!{-$PdS1sQ1mQ!t4'g00RGS1tQ1=g00Rg!wu$I!w~'MQ1GQ!#3|%MO2dO3O3S1uf5!v<&Ig00MCS1vQ1B!s6$!t3$T7S1wQ10Q1EO1S1x!st$xQ1`!st'xQ1`!#4r%yO2S1zO2O3n010!s#$20001g00TaS1{!zf'Z!sb';Q1Z!sb&|!x:$7O1S1}O2S1~!vK%Q1og00VDS20Q1>Q1<O1S21g00V^!s3$O2S22g00`j!w+$Qf5Q1|f4!zI%jS23!uw$IQ1yg02<WQ20Q1tg00\AS24Q23O1O2g02>DO=g00^nS25Q16f0O1Q16f!{#$!wo%6f2O1f1f0!zy&@Q1wf3f2O2!s/%1!wq$26!#91$!sI,2f1!sI%2!#7z$!ss&3O1!sA$3!#9a%27Q26!sB&4O1!t$$!sB&g00_jf2!tJ%f0n20!v{'12!s-%0i212b2!{U$1i222b1!s2$2i231n!s1$3S28Q!uR427pB1121!s+$2!s+$3S29f0!wa$!#3[41Q1YO1S2!#7i'S2;!~l%2<Q1{Q1[Q!x+$2=!w/$@Q2;O2!v&+Q1;Q2<!v+$!s1$=O2O3dO4i241HpB2124!{z'!tI$!t&$!y>&2;!y>%2>Q1~O3g00`NS2?Q1<Q2<!sY$!}T-8!}T%!s,$Tf8!}T$2@!}@'cf7!~O$!{N$7!}0$!t`$!{A0O3O2S2AO2O3f0f6f5!#6l&!#3T%7!#3T/4!#3T&2BO3S2C!#3W/4!#3W&2DO3S2EQ1]!sw%S2FO3i251b!wi$5g00gWS2G!uE$JQ1;f!tS$H!uU&!u86f0!}3$O3Q2<!ts&2FO3!su%Q!sp&e!sf:!{1$!s^71sQ1U!sR'fQ2<!#9d-Q1tQ1=Q1uQ1f!v&$f!#3@$NfS2IQ1B!s7%O2Q!~g7Q1{Q2>!y:&J!s}1hQ!#9o&Q!~0$og!~0%!tQ$>f5f4g02@1S2K!~1/A^!~1%Q24Q2K!~+&CKO=Q28Q!{0;1Q!{$/L!{$&M!tl$<!tl&N!{$'L!{$3M!{$,N!{$&!z{7L!z{-L!z{&OQ2JO3Q!zv&M!zv39!zv%!s,$Tf9!zv%P!z608!z605!#8s+2QQ1^Q!wI%!s2$O2Q!z~+7f6!z~/!sR%!z_+5!z_&O3Q1]!sR%S2R!y]22B!y]'P!so32If0!t:&Q2M!t;&!sg5D!sg;!zG%!s_61s!zs,2EQ2M!}?02Eg01X6S2SQ2Og00h5S2TQ10!#@x&!#B2&2UQ1CQ2U!#Bq31!#Bz,!#Ae1!s%83O1!s$KS2V!xm&2UQ2V!xm&W!~e%X!}%+!{P$2E8!{P&2EQ2Of6f5g02F`S2YQ2Wg02HM!{J-Y!{J&J:O;!{J0]Q2SQ2MQ2TQ!uh+!tT$!#AG$S2Z!{8&1\!{821]!{8,Z!{8=1\!#=M,\!uI$Q2X!{5+1]!{53:!{5%!s,$Tf:O1O4!{209!{206!{2+!z[06!z[+S2[f0f8f7!xp,[Q1]!s8%!yJ'g01j^Q2PQ2RO2Q2Zf0O6!uB%O7Q2I!{,$`!v_$Kgf4O1O6!|?$C!|?$g01R[S2\f7g01TGS2]g01TgQ16Q15O1S2^Q1<O2S2_g01UGS2`Q!s9$!{k$BO4g01A=S2aQ2_O1S2b!uA%2B!#?\&1;XO2S2cQ20Q21g01UgS2d!|l%!uZ$6O6Q2N!u&01vQ2H!u&'MJf3Q1`Q2ag01A]S2eO1g01BIQ!s0'iQ1@!s0$CG!s0'FSg01DIS2f!s8'E4g01ESS2gQ2gg01F3S2hg01G7Q1@g01GbS2i!y6$M!v3$O2Q!s6&`O2!u]$HlO7g01ILQ!s|&Q2h!sQ$Inf0f2!ug+J`S2j!z,&tg01K@f0f2O2Q2jO3dg01Kl!t6%f1O3O4i264__ff!ut$6i278__varmap!s8$7i285__wit!s5$8Q1LQ1M!td$f0i297__arith!sD$9O3!xK$f6!xJ$f2O6Q2=!vz1lQ1qQ1r!#;p&j!s+$AQ1<f0Q1b!#4o+0!sE%O2Q1pQ2\f5Q2]Q2_Q!xo/1jO4!s=7iO4Q2bO3!{>&jQ!xn'Q!xi%1j!xi,0!#I\$O2O4O4O4i2:2Hv!tS$:i2;3R1!#Cj$;i2<1!s>%<i2=3rom!s3$=i2>1!s1%>i2?4regs!s4$?i2@4RCa!#DE$@o").
Qed.

(* [comment removed for export] *)

Theorem s8_adler32_null {RCa1 : RunCtx}  : S8_adler32_null_stmt.
Proof.
  intros regs m rom retw R1 Hret R11 R12.
  destruct (wrap_run regs m rom 0 R12 ltac:(lia)) as (r0 & M0 & S12 & Er0).
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (s8_adler32_z_null r0 m rom retw ltac:(rewrite G by (intros E; discriminate E); exact R1) Hret
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12) as (r & M & V & K).
  exists r. split; [|split; [exact V|]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.
