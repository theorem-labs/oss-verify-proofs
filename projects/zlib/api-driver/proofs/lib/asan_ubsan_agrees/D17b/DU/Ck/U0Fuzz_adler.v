(* reloc14 b08abc98a813fae06f3bb8ade75ba54d *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0FuzzIface U0Fuzz_adlerA U0Fuzz_adlerB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_adler () := KReplay.lz_vm "##}NC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWf!sIA7Z_to_bvC;!ucZ4D17b2DU2Ck<U0Fuzz_adler4am13!v{29Datatypes6option00!tFt8am13_img!t$g:!t$%Base6img_ok!y'\7FuzzMem>readable_growsC:!svZ5WorldMTgt_checksum_fuzzer_dsl!sQ%1M?loaded_segments!w5t:!w5$!uA$I!{+?!|v93and00C56Stdlib6ZArith6BinInt1Z2le!|%@1!s`>t!~7:x!tY4!zT,4list!~Wg3rdn!tj<3addK!tQ;3nat!~Q4!sE21K!|eC!sH=!uY%2!sFB1!y>zframe!v}\5Frame9!sk$_mod!x6=prod00K!sFA!yT=3sub!sC<6eq_dec!tK26Specif7sumbool00C!{V8not!#3Hc8bytes_at!tq=to_nat!tQ88eq_ind_r!#9M72eq01!tpd?!tp'!x_%1!}A8!#:`$0I4!u;&9micromega:ZM!s1';!uP%!tS$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKin!zY>uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#3b=!ur$!#4lD2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!wX?!}f%K!sFA1!t@A=!t@0C!zH<4find!sE6;ZifyClasses;rew_iff_rev!~A=of!~A$!#4q;max!t6B5mkrel!#3'8!tM%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!x6<3nat!}N8!t6+@!vR%_!#5t$_eq!v\<8max_sp!#843!#5{%or!}x8!#4f:2!|jD5Psatz06!sOK2!tLN1!#64?3!sD@!#46F6!sJF5!sJF3!#40H!taG7!#4TD!#4wE4!xk85False!xn8!t|65!t5E7!}z=pow!#M6tupro_runI!#=|Z6CatSim6msteps!#S-gmks!#ANaLib6lkeep!#LQt3UPKC9!s{Z3cks7CkModel?!su%2_z_model!uh\<RefMemcpyLib8!ul$_cs!#7p77and_indK!#4w:2!s@<!#;9+5Lists4List2In!t686!#E,$!wCg=!wC/A7ua1_run!#5qJ4!}$>3Pol!#YdA3!#F{c7byte_at!v%u3ULHC=!{DsFXG4RUNZ8uepi_any!|OuaM2!}LvKE!#L19x!#E:3!#Vl,!#LL\!#5N%<!#5N$_trans!}yi<callee_saved!|m<sym!sB89False!}4y;uhalves_run!#5Zg4lo16!spihi16!#<&;;lt_ge_cases!t=iNMAX!w#tB9ubody!v}$!t&t3UKP!s|u:ulong_hea!z-v4CK16!u&u7NEG5552!t$u4ULH!#^lt8ust2!y'$!#B:c6regupd!tqt7aM2!#k,j!t#09aM2!#j:%!t%x!#bb`!vv+:getr_other!{mu9CK16_kep!#`R86or_!#\S/!#uY<0!#G}c=incl_regs_dec!#@duCKR!#4T{body!#z\:?!s<2>Riscv!sE+@word_to_le_bytes!|Qys!#5Fh!t#06!t#$8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).
Section FXG. Context {fx : FPState}.

(* ========================================================================= *)
(** ** The frame                                                              *)
(* ========================================================================= *)

(** memory after the thirteen spills (outermost = last store) *)
Definition am13 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes m
    (Z_to_bv 64 (usp - 8)) (W8 (getr regs 1)))
    (Z_to_bv 64 (usp - 16)) (W8 (getr regs 8)))
    (Z_to_bv 64 (usp - 24)) (W8 (getr regs 9)))
    (Z_to_bv 64 (usp - 32)) (W8 (getr regs 18)))
    (Z_to_bv 64 (usp - 40)) (W8 (getr regs 19)))
    (Z_to_bv 64 (usp - 48)) (W8 (getr regs 20)))
    (Z_to_bv 64 (usp - 56)) (W8 (getr regs 21)))
    (Z_to_bv 64 (usp - 64)) (W8 (getr regs 22)))
    (Z_to_bv 64 (usp - 72)) (W8 (getr regs 23)))
    (Z_to_bv 64 (usp - 80)) (W8 (getr regs 24)))
    (Z_to_bv 64 (usp - 88)) (W8 (getr regs 25)))
    (Z_to_bv 64 (usp - 96)) (W8 (getr regs 26)))
    (Z_to_bv 64 (usp - 104)) (W8 (getr regs 27)).

(** ... and after the block phase's two literal spills *)
Definition aM2 (m : word -> option byte) (usp : Z) (regs : bvmap 5 word) : word -> option byte :=
  wbytes (wbytes (am13 m usp regs)
    (Z_to_bv 64 (usp - 112)) (W8 (Z_to_bv 64 NEG5552)))
    (Z_to_bv 64 (usp - 120)) (W8 (Z_to_bv 64 5552)).

Lemma austk8 : forall (m m' : word -> option byte) (usp z : Z),
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> 128 <= usp < two64 -> mem_grows m m' ->
  usp - 128 <= z -> z + 8 <= usp -> store_ok USEGS m' (Z_to_bv 64 z) 8 = true.
Proof.
  intros m m' usp z Hstk Husp Hg Hlo Hhi.
  eapply store_ok_mono; [exact Hg|].
  eapply (store_ok_sub USEGS m (Z_to_bv 64 (usp - 128)) _ 128 8);
    [u_norm; lia | exact Hstk | u_norm; lia
    | u_norm; change (Z.of_nat 8) with 8%Z; change (Z.of_nat 128%nat) with 128%Z; lia].
Qed.

End FXG.
Ltac grows := repeat (first [ apply mem_grows_refl | eapply mem_grows_trans; [| apply wbytes_grows] ]).
Section FXG. Context {fx : FPState}.

Lemma am13_grows : forall m usp regs, mem_grows m (am13 m usp regs).
Proof. intros. unfold am13. grows. Qed.

Lemma aM2_grows : forall m usp regs, mem_grows m (aM2 m usp regs).
Proof. intros. unfold aM2, am13. grows. Qed.

End FXG.
Ltac fm1 := eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ].
Section FXG. Context {fx : FPState}.

Lemma am13_frame : forall m usp regs, 128 <= usp < two64 ->
  frame_mod m (am13 m usp regs) [(Z_to_bv 64 (usp - 128), 128%Z)].
Proof.
  intros m usp regs Husp. unfold am13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma aM2_frame : forall m usp regs, 128 <= usp < two64 ->
  frame_mod m (aM2 m usp regs) [(Z_to_bv 64 (usp - 128), 128%Z)].
Proof.
  intros m usp regs Husp. unfold aM2, am13. repeat fm1. apply frame_mod_refl.
Qed.

Lemma aframe_ro : forall m usp, 128 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> img_ok m -> RO_HI <= usp - 128 \/ usp <= RO_LO.
Proof.
  intros m usp Husp Hstk Hi.
  pose proof (store_ok_off_ro m (usp - 128) 128%nat Hstk ltac:(lia) ltac:(change (Z.of_nat 128%nat) with 128%Z; lia)
                ltac:(change (Z.of_nat 128%nat) with 128%Z; lia) Hi) as Hro.
  change (Z.of_nat 128%nat) with 128%Z in Hro. lia.
Qed.

Lemma am13_img : forall m usp regs, 128 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> img_ok m -> img_ok (am13 m usp regs).
Proof.
  intros m usp regs Husp Hstk Hi.
  pose proof (aframe_ro m usp Husp Hstk Hi) as Hro. unfold RO_LO, RO_HI in Hro.
  unfold am13.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  exact Hi.
Qed.

Lemma aM2_img : forall m usp regs, 128 <= usp < two64 ->
  store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true -> img_ok m -> img_ok (aM2 m usp regs).
Proof.
  intros m usp regs Husp Hstk Hi.
  pose proof (aframe_ro m usp Husp Hstk Hi) as Hro. unfold RO_LO, RO_HI in Hro.
  unfold aM2.
  repeat (apply img_ok_wbytes; [ | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; unfold RO_LO, RO_HI; lia
                                 | rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia ]).
  first [ exact Hi | apply am13_img; assumption ].
Qed.

(** the two literal slots read back (addresses spelled from [sp = usp - 128]) *)
Lemma aM2_s16 : forall m usp regs, 128 <= usp < two64 ->
  rdn USEGS (aM2 m usp regs) (Z_to_bv 64 (usp - 128 + 16)) 8 = Some (W8 (Z_to_bv 64 NEG5552)).
Proof.
  intros m usp regs Husp. replace (usp - 128 + 16) with (usp - 112) by lia. unfold aM2. rdn_solve.
Qed.

Lemma aM2_s8 : forall m usp regs, 128 <= usp < two64 ->
  rdn USEGS (aM2 m usp regs) (Z_to_bv 64 (usp - 128 + 8)) 8 = Some (W8 (Z_to_bv 64 5552)).
Proof.
  intros m usp regs Husp. replace (usp - 128 + 8) with (usp - 120) by lia. unfold aM2. rdn_solve.
Qed.

(* ========================================================================= *)
(** ** Prologue, epilogue, the two [sd] of the long path                      *)
(* ========================================================================= *)

Section TOP.
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].

  Ltac sdz F D aa oktac :=
    chain_step;
    [ reflexivity
    | eapply step_sd_at with (a := aa);
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; zbv
      | gres; reflexivity
      | oktac ]
    | step_simpl ].

  Ltac ldz F D vv E :=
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

  (** registers the prologue leaves alone: everything but sp (it only stores) *)
  Definition UPK : list reg := [1; 3; 4; 8; 9; 10; 11; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

  (** errmsgstr+0x720 -> errmsgstr+0x758: [sp -= 128] and the thirteen spills *)
  Lemma upro_run : forall regs m rom (usp : Z),
    getr regs 2 = Z_to_bv 64 usp ->
    128 <= usp < two64 -> store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x38)) : word) (am13 m usp regs) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 128)
      /\ lkeeps UPK regs r.
  Proof.
    intros regs m rom usp R2 Husp Hstk.
    eexists. split.
    - stepz F_adler32_z_x0 D_adler32_z_x0.
      sdz F_adler32_z_x4 D_adler32_z_x4 (Z_to_bv 64 (usp - 8)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x8 D_adler32_z_x8 (Z_to_bv 64 (usp - 16)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_xc D_adler32_z_xc (Z_to_bv 64 (usp - 24)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x10 D_adler32_z_x10 (Z_to_bv 64 (usp - 32)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x14 D_adler32_z_x14 (Z_to_bv 64 (usp - 40)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x18 D_adler32_z_x18 (Z_to_bv 64 (usp - 48)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x1c D_adler32_z_x1c (Z_to_bv 64 (usp - 56)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x20 D_adler32_z_x20 (Z_to_bv 64 (usp - 64)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x24 D_adler32_z_x24 (Z_to_bv 64 (usp - 72)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x28 D_adler32_z_x28 (Z_to_bv 64 (usp - 80)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x2c D_adler32_z_x2c (Z_to_bv 64 (usp - 88)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x30 D_adler32_z_x30 (Z_to_bv 64 (usp - 96)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      sdz F_adler32_z_x34 D_adler32_z_x34 (Z_to_bv 64 (usp - 104)) ltac:(apply (austk8 m _ usp); [exact Hstk | lia | grows | lia | lia]).
      apply mst_refl.
    - unfold UPK. post.
  Qed.

  Definition UKE : list reg := [3; 4; 10]%bv.

  (**         -> ret: the thirteen reloads, [sp += 128], [ret] *)
  Lemma uepi_run : forall regs M rom (retw : word) (usp : Z) (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : word),
    v1 = retw -> ret_ok retw -> getr regs 2 = Z_to_bv 64 (usp - 128) -> 128 <= usp < two64 ->
    rdn USEGS M (Z_to_bv 64 (usp - 8)) 8 = Some (W8 v1) ->
    rdn USEGS M (Z_to_bv 64 (usp - 16)) 8 = Some (W8 v8) ->
    rdn USEGS M (Z_to_bv 64 (usp - 24)) 8 = Some (W8 v9) ->
    rdn USEGS M (Z_to_bv 64 (usp - 32)) 8 = Some (W8 v18) ->
    rdn USEGS M (Z_to_bv 64 (usp - 40)) 8 = Some (W8 v19) ->
    rdn USEGS M (Z_to_bv 64 (usp - 48)) 8 = Some (W8 v20) ->
    rdn USEGS M (Z_to_bv 64 (usp - 56)) 8 = Some (W8 v21) ->
    rdn USEGS M (Z_to_bv 64 (usp - 64)) 8 = Some (W8 v22) ->
    rdn USEGS M (Z_to_bv 64 (usp - 72)) 8 = Some (W8 v23) ->
    rdn USEGS M (Z_to_bv 64 (usp - 80)) 8 = Some (W8 v24) ->
    rdn USEGS M (Z_to_bv 64 (usp - 88)) 8 = Some (W8 v25) ->
    rdn USEGS M (Z_to_bv 64 (usp - 96)) 8 = Some (W8 v26) ->
    rdn USEGS M (Z_to_bv 64 (usp - 104)) 8 = Some (W8 v27) ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) M rom) (mkst r retw M rom)
      /\ getr r 10 = getr regs 10 /\ getr r 2 = Z_to_bv 64 usp /\ getr r 1 = v1
      /\ getr r 8 = v8 /\ getr r 9 = v9 /\ getr r 18 = v18 /\ getr r 19 = v19 /\ getr r 20 = v20
      /\ getr r 21 = v21 /\ getr r 22 = v22 /\ getr r 23 = v23 /\ getr r 24 = v24
      /\ getr r 25 = v25 /\ getr r 26 = v26 /\ getr r 27 = v27
      /\ lkeeps UKE regs r.
  Proof.
    intros regs M rom retw usp v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 Hv1 Hret R2 Husp
           E1 E8 E9 E18 E19 E20 E21 E22 E23 E24 E25 E26 E27.
    eexists. split.
    - ldz F_adler32_z_x4f0 D_adler32_z_x4f0 v1 E1.
      ldz F_adler32_z_x4f4 D_adler32_z_x4f4 v8 E8.
      ldz F_adler32_z_x4f8 D_adler32_z_x4f8 v9 E9.
      ldz F_adler32_z_x4fc D_adler32_z_x4fc v18 E18.
      ldz F_adler32_z_x500 D_adler32_z_x500 v19 E19.
      ldz F_adler32_z_x504 D_adler32_z_x504 v20 E20.
      ldz F_adler32_z_x508 D_adler32_z_x508 v21 E21.
      ldz F_adler32_z_x50c D_adler32_z_x50c v22 E22.
      ldz F_adler32_z_x510 D_adler32_z_x510 v23 E23.
      ldz F_adler32_z_x514 D_adler32_z_x514 v24 E24.
      ldz F_adler32_z_x518 D_adler32_z_x518 v25 E25.
      ldz F_adler32_z_x51c D_adler32_z_x51c v26 E26.
      ldz F_adler32_z_x520 D_adler32_z_x520 v27 E27.
      stepz F_adler32_z_x524 D_adler32_z_x524.
      stepret F_adler32_z_x528 D_adler32_z_x528 retw ltac:(rwR; subst v1; reflexivity).
      apply mst_refl.
    - unfold UKE. post.
  Qed.

  (**         ->        : the two literal spills of the long path (and [s5 = 5552]) *)
  Lemma ust2_run : forall regs m rom r0 (usp : Z),
    getr regs 2 = Z_to_bv 64 (usp - 128) -> getr regs 21 = Z_to_bv 64 NEG5552 -> getr regs 22 = Z_to_bv 64 4096 ->
    128 <= usp < two64 -> store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_adler32_z + 0x198)) : word) (am13 m usp r0) rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x1a4)) : word) (aM2 m usp r0) rom)
      /\ r = regupd regs 21 (Z_to_bv 64 5552).
  Proof.
    intros regs m rom r0 usp R2 R21 R22 Husp Hstk.
    eexists. split.
    - sdz F_adler32_z_x198 D_adler32_z_x198 (Z_to_bv 64 (usp - 112))
          ltac:(apply (austk8 m _ usp); [exact Hstk | lia | unfold am13; grows | lia | lia]).
      rewrite R21.
      stepz F_adler32_z_x19c D_adler32_z_x19c.
      sdz F_adler32_z_x1a0 D_adler32_z_x1a0 (Z_to_bv 64 (usp - 120))
          ltac:(apply (austk8 m _ usp); [exact Hstk | lia | unfold am13; grows | lia | lia]).
      apply mst_refl.
    - reflexivity.
  Qed.
End TOP.

(* ========================================================================= *)
(** ** The contracts                                                          *)
(* ========================================================================= *)

End FXG.
Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; (first [solve [liafast_keep_section; tauto] | tauto]))
    end.
Section FXG. Context {fx : FPState}.

(** the thirteen spill slots of [am13] / [aM2] read back *)
End FXG.
Ltac slots13 := unfold aM2, am13; rdn_solve.
Section FXG. Context {fx : FPState}.

Section RUNZ.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 128 <= usp < two64.
  Hypothesis Hstk : store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 128.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  (** the epilogue from a state on [am13] or [aM2] whose sp is right *)
  Lemma uepi_any : forall regs r2 M,
    (M = am13 m usp regs \/ M = aM2 m usp regs) ->
    getr regs 1 = retw -> getr r2 2 = Z_to_bv 64 (usp - 128) ->
    exists r3, msteps USEGS (mkst r2 ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) M rom) (mkst r3 retw M rom)
      /\ getr r3 10 = getr r2 10 /\ getr r3 2 = Z_to_bv 64 usp /\ getr r3 1 = getr regs 1
      /\ getr r3 8 = getr regs 8 /\ getr r3 9 = getr regs 9 /\ getr r3 18 = getr regs 18
      /\ getr r3 19 = getr regs 19 /\ getr r3 20 = getr regs 20 /\ getr r3 21 = getr regs 21
      /\ getr r3 22 = getr regs 22 /\ getr r3 23 = getr regs 23 /\ getr r3 24 = getr regs 24
      /\ getr r3 25 = getr regs 25 /\ getr r3 26 = getr regs 26 /\ getr r3 27 = getr regs 27
      /\ lkeeps UKE r2 r3.
  Proof.
    intros regs r2 M HM R1 T2.
    apply (uepi_run r2 M rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
             (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
             (getr regs 26) (getr regs 27) R1 Hret T2 Husp);
      (destruct HM as [-> | ->]; slots13).
  Qed.

  (** the whole function *)
  Theorem uadler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_adler ()) [] "#2Xzp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q1<g003fS1?f0g004mS1@Q!t5$5PS1A!sx$g005nS1Bg006JS1CQ15Q!sA&O2dO3S1DO2S1Ep,4retwO3Q!t#$Q1?f1Q!su$!sU$!tm,FQ1BQ!sn&F!si&GO2g006mS1HQ1;p,3uspO2S1I!su/2!su1!v1$JO1S1K!sx-K!sx&LO2Q!ss&1aO2S1M!sq/3!sq-1!sq&NO1S1O!sq-O!sq&P!sq,3adrO2S1Q!ss/4!tf12!sy$!uc&RO1S1SO1S1T!t$-T!t$&U!t$-lenO2S1VO3g007SS1Wp,1m!v%%f5O3!ws%8iS1XQ!xp&8!t2%YO1S1ZpB1000S1[g009K!sb-6p,4Huspp,4Hstkp,4HimgO6g00:eS1\f0!xS$<;S1]g00=KS1^p,1mf1!uf%!tj%g00?:!s|-7O3p,3HrdO7g00@VS1_g00A4S1`g00AOS1ag00AkS1bf0O2S1cg00BIS1df0!ud'!xc$BeS1eQ1Y!s%$>Q1Xg00C?S1fQ!uO%gO1S1hg00C_S1iQ1^f4!vR%g00DeS1j!tt%f2O2O2S1kg00EBS1lg00EaS1mO1O4g00F@S1nQ1gg00FbS1oQ1Y!{Z$GBS1p!t9$O3O2S1qO3i201bpB0120O2!vu%i211ipB1121S1rg00Gb!v&-8!w$&!t7$I>S1s!v^$2Q1og00JG!y>$_O2S1tg00Jg!s6%!u<+KGS1u!sq%!yZ'!}h$vO1S1wO2S1xO2S1yQ1wO4Q1pQ1tO1O3S1zO3S1{Q1[Q!t@&0Q!s:%|g00KdS1}!w0%Q1b!w1$LDS1~!w'$_!s?,3S20g00LdS21Q20O1S22O2Q1~Q20Q22!sU$fQ1_!y;$M=S23Q1^f3!w<%g00NGS24!x@&1O4Q!sF$!v;&adrQ!sC/S25O3f0Q!t@$NgS26!u~$b!s+$cQ1dQ!x=+1O2!|_-!s%~!s%mvO1!s$'S27!s3,!s$~!s$$S28O2Q1a!#7=&f2!s5&!vj'3O2Q1x!{2'!w3$`!w6%f0f4O!sU$!}9/hQ!|w$p,1mQ1kQ1lQ!|U%Q1qO3!|#'S29!sv%!{}%!#5e+C!#5e&TQ1BO3S2:!#5<&!t:$3!tN26!tN<fA!tL=!tI4!za%!z<%f;!z:+f6!zS:!s?%O3i223HMr!sp$2i233R12!s3$3i243Hrd!s3$4i256Hbelow!s6$5i263Hn!s3%6i274Hlen!s4$7i283!s3$0128!wN$b!}7$!{E/!s7$S2;Q!x%2!sO&aQ2;!wx<!sJ$O2S2<Q!wI;BQ!w;,!sU%!w<$2<!w-9@!w-Ig00OES2=!w31!vt0Q1b!vu$2!sf$!s+%!sr%4!s+$5!s+$6!s+$7!~v%f0p,!v\%,!vp$,!w-',3Hrdf9f6O<i291e!s[$9f0O1Q22g00O_!tL&f4!#3k,!v~'xQ1wf3Q1Bg00Q0S2>!vc$pg00QLS2?O1Q1fQ2?O1g00R8S2@Q1_f1O2S2Ag00RVS2B!#5K&S4S2Cg00SXS2D!s;'TCS2Eg00TbS2FQ2Fg00UBS2Gg00UbS2HQ!sQ&Q2EQ!sG$Q!sB$VFS2IQ1_g00W1S2J!td$!#B+&S2Kg00WTS2Lg00X;S2M!sF$3O2S2NO4g00X^S2OO7S2Pg00Y>S2QQ2FO1Q!t?9Q!t:$Q!t5&!z1$RQ2LQ2NO4Q2OO7O8g00Y`!sb,GO2S2Sg00ZBf0f2Q2=g00[4S2Tg00[TS2UO2S2VQ1>Q!s9$\4f0f2O2Q2UO3dg00\`!t:%f1O3O4S2Wi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!x\$=!sr$!#5/+0!|;&bf1!zY0=f0!#@:&4HadrO2i2>7__arith!s~$>i2?;liafast_de!tJ%?S2Xg00]?!#6+-g00]jS2Y!#:W-1S2ZO2S2[!}K$!sT2^JS2\Q1b!#CJ'2]O2S2^!sR$g00^g!u<$!u?%_f0i2@1x!uU$@!s9%!x}%_LQ1af!uZ$O1i2A1y!sJ$A!sP&2[Q2^g00_j!st'!s%/j!t$$!s{'!s19!s_'!vt$g00`P!tJ+a3Q1j!tJ&4O2i2B1m!s]$Bi2C1!#4y$C!#D<'!~I$=!#?'$!w3$Q2ZQ2]g00aWS2_g00b<S2`!tm,2YQ2Y!te:2`!sr%Q2Yf0O1!#3@%@!wD-Q2]Q2!sn%!sz'24!si0Y!s:$\Q!#EA$!s<%g00b[!si%!#@z%!u%'!#EQ$<O<OBQ1xQ1x!tO&1xO2O<g00cH!x<-g00cjS2aQ1`Q1d!xU0b!#B%$Q2]!s:&3O2!sM$a!#BU,!sJ+Q1bO3O!|9$]Q1_p-0p-0Q!x40oQ2?g00dDS2cg00e0S2d!wg%eYS2e!sJ$l!s%-m!zY%f!s,%gO2Q!sV$Q!sQ%2fO2!s1&1mO2S2hO3O3g00fBS2iO2Q1pQ2?O1O3!#5a,fnS2!y?$!wl%2O2S2kf1Q!s;/4O2f3g00gLS2lQ1_O1O4O4Q!#6/%Q2C!#5R9gj!s?:hNS2m!sB:i2S2n!sB7f6O6!#5MA!#6<$2!#6\'og00iVS2p!sA'4O2S2q!#5b&7Q!tT9!t4BqQ2LQ2R!sl&Q!t|:7O6!t1%!#7W&!vD;j=!tRYp!tR,O6!t5B!s=<!t3@K!u_$!vM'Q!#9qFg00jaS2r!sf$NQ2qO3Q2Lg00kDS2s!wk-!#S8%2!#:J&wO2S2tO3S2u!#:I'!uKD!u4@R!u4UQ!u/,oO3S2v!si$!t_,!s$%Q2SQ2W!#:}$!#:q$!#:h$!#:`$i2D4__x!#4D$Di2E4__x!#AI$Ei2F4__x!#AQ$Fi2G4__p!#;@$Gi2H4__p!s^%H!#3452aQ1`f4!#3f$f1f3!#4,+f3Q1bO2f5!#H%$!sG$4Q1b!~\$kgS2w!#E-&!#<I+5!#:v&f3f6O2Q1uf5!wM$!#E[+aQ1b!sB%!sN$4!sZ%uf6!sN0!s+812=!s+$D!s+$E!s+$F!s+$G!s+$Hf0!u?'!tv$Q2b!#7b'usp!#W1&f2f3!#DO,4HlenO:!#=w&I3z13!s3$Ii2J3H!s3&JO4Q1BQ!#D0&Q!#D'-Q2A!#4fA!~rYt!#BD/!sSBNg00lDS2x!{c&28O2S2y!#4E'S2z!zm,m!{a\s!{2'!|e${!t,&S2|!sdB{Q2xg00lk!s4$!}U%FO2Q1;O3!tr+!{mC!s\$`!yP$w!#CM$df0!u`$O2S2}!sB'bQ1uf1!~]&~O2S30Q1dQ2~g00mNQ1F!zn$:O1O2!z00!#D1&!#]}%!#at$31!y0%!#Cr$O;i2K2Hz!t^$Kf0O1i2L1sn200112L0002111291112C!sY$Li2M2Hf!sW$Mi2N2M'!s2$NQ1[Q1|!#Q,41!#XA5Q25O3!tv-Ng00mkp,2fxf!#_6&ro!#\82!#`:%O8Q1eQ1=!s%$`g00oES32Q1^g010NS33!sn%;Q1@Q1;!#X~61!s+1!s//RO1S34O1S35!#VF%36!s,%!#Wb3S38!#cD&;Q38O2dO3Q1<e!u6,O5Q!t\'0!t\7!tJ-!t,79!t,-9!t,+S3:Q!#d5/;O3!t='O3!yJ$!#RP&0Q1GO2S3;Q1yO3g011US3<g012]S3=f;f0!#B[$i2O1r!x4$OO2!v{/Q!vv$!u;+<!u;&!uo$O3S3>!ub@!u7$O3S3?!u#1<!u#?!#Xt$F!s`&@O2S3A!u5$S3BQ3<Q3=f<!u-'!u%%!u#-e!zC$[!u05>Q!tz1S3C!sB+1!#kk%!|:$!sD&D!tg2!#k{'K!tg&EO2S3F!#c4&142S3Gp,1aQ25!}t$3HO3S3I!z_$15GS3Jf>!#`M$|!}\%i2P2m!|I%P!u@'O2f0!w?1!tt,0Q!ve3>!ve3!v?+>!v?'!v#5?Q!w{:1!t-4?!wm<1Q!w_%K!w_$!tC&?f1!#<[$!wTEB!tS4!w6&!vO$Q3JfB!vJ0!vD6!sw1A!uL;3!uL4A!uL<4!uL&L!uL/Bf4!#?%'!sO'5!sO&M!sO/C!#nM$!usEF!usDF!usC!tX+7!tX$!tU/Ff8O3Q26!sG&GQ3EO2!s3$>Q1<f0Q1M!#]^&fDQ1?f9!sH$S3Nf0Q3Eg016VS3O!#9n$!#s+%3PQ1d!{C%8O2S3QQ2a!sv$6Q15O1S3R!#rJ,3O1!|1&SQ3EO3S3T!sU&!sM0!#rk&!sR&U!sR&V!sR77!sM+W!sM&X!sM78O1S3Y!sP&Z!sP&[!tK:7O1S3\O1S3]!sX&^!sX&_!sX,3E!s:&`!sl4O!s\&a!sH$!sE,2:!s72!#u\-3\!#8#$b!sc&c!sR<1!sR+d!sR&e!s~>1J!sR%f!sR&g!s~>1JO1S3hO1S3i!sU&j!t%?N!t%%k!sR&l!t%?!sR&m!sR&n!s~?S!sR%o!sR&p!s~?!sR&q!sR&r!w%?4!sR%s!sR&t!sR;3!zx$u!sM&v!sM&w!}&%!s$5S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}Q3PQ3QQ!|I&w!#}D'3~!|K$3usp!|M%40Q3}Q3~Q4!#9f%!#~b&1Q1Zg0173S41Q3TQ3|Q41Q3VQ3{!s/$XQ3z!s/$[Q3y!s/$_Q3xg017MS42Q3`Q3wQ2=!zw%O2O3!s$,i2Q2H!#Io$Qi2R2H!#3T$Ri2S2H!#Mr$S!#DQ&5i2T2H!#\5$Ti2U1H!s1$Up,2HaO5g017gS43!|-'=O3eO2O6Q!#4C'9Q!$#N$M!#47-HQ3a!#471Q!#47&S44!#4:$:!sK$f1Q3aQ3O!vp&!}D,SQ3aO3S45!s:-U!s:&6!s:-W!s:&7!s:-Z!s:&8!s:-^!s:&9!s:-E!s:&:!s:-a!s:&;!s:,2:!s:&<!sN-c!s:$!s7-e!s73g!s73j!s73l!s73n!s73p!s73r!s73t!s73v!s7&!{D+S4=!{E24>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4E!{J,!z}$Q4E!{-;Q41Q45Q4D!s/$6Q4C!s/$7Q4B!s/$8Q4A!s/$9Q4@!s/$:Q4?Q42Q4;Q4>!{,'aO2S4F!{0/O!{+&!z~%!zx2!zr%!zm0Q!zh&a!zh7:Q!$-E$Q!zh/I!#s,%!zh-V!zh,G!zh%;!sK$f2!xw$!zh72:O3S4H!s:-U!s:&I!s:-W!s:&J!s:-Z!s:&K!s:-^!s:&L!s:-E!s:&M!s:-a!s:&N!s:,2:!s:&O!sN-c!s:$!s7-e!s73g!s73j!s73l!s73n!s73p!s73r!s73t!s73v!s7&!zh-P!zf1QO2S4RO2S4SO2S4TO2S4UO2S4VO2S4WO2S4XO2S4Y!zk4Y!zk@HQ4X!s/$IQ4W!s/$JQ4V!s/$KQ4U!s/$LQ4T!s/$MQ4S!s/$NQ4R!zt$OQ4Q!zt&2:O2S4Z!zt1!zvZ2:!zv7;Q!$5;$VO3Q!$-M+!#v/&Q!$-M2!s?&3S4[Q21Q4[O1S4\!sO%4[Q4\!#F5FN!#F5CN!#F5B4[g018>S4]!tk-_!uM,@!vY&^!$%O%0O2!}/&8f3!u='f0!v$/?Q!#}j-!#y%'4_O3g018Z!u2%H!xb'3!$6x'fF!#^=,!#^@5!#lH$kf1Q!#l<'!#^RC!#[w?vQ2xQ!#]V'S4`!#]T'4`!#[nB!s+$D!ty'dQ1jf0!w3$!$%_$!s7$!$-_$28!#[F0!#b>$!$8k&!uw+Hnw!zO&!#[N%S4aQ2Xf@p,1af6f5f0!zF$!vB-oQ2?Q2c!#p[$g01:4!s-&]!s-%;>!#h{'!#qJ'mO1O2O3Q2hO3Q!#pl8!#bJF!#a^@Q2pQ2K!#i83P!#_cG>Q1_f0!|1,!#f{-!#|<6lenf3O2!vY/!#|L&@!#Y/=AQ3:fI!#Xw;1A!#]66!#[g'!#[j'5O1O1S4b!#[o0!s$'S4c!#[w+4c!#[w+4d!tJ,!#Yg4LO2S4e!|Q&!#Wk%1o!xC&\S4fQ1^!sf$adrO3Q1p!{u%3!~E$3Q3<g0!t3$gfAf0O3S4h!~]+!#\<@BQ3?fJ!v3<!uD$O3S4i!sK,!u443EO2S4j!u46Q!u/%J!u/>Q4gfB!#\:TR!#5`CR!#ToC!v,6DQ3?fL!s{'S4k!v0-4i!s@,!uz/!up?L!upBD!#[k<EQ3?fM!w`41Q4i!s=,!tV/!#^H&!tV7M!tVBE!#[~LV!w@DV!#[~PGQ3?fO!u_43Q4i!s=,O!#[m3!z3$l!ui=P!uiBH!#\C8!s}$m!s}=Q!s}BI!#\qJZ!vfDZ!#\qN!u-$n!u-=S!u-BL!#]J0M!#]k%!#HO,y!#HO+ofE!#]M%@O2S4pf0Q3@!#P<9@O3S4q!s:-@!s:&r!s:-U!s:&s!s:-W!s:&t!s:,!#Vc+4!#\}&4u!sM$!sJ7R!sJ+v!sJ<1!#^D+S4w!sW+x!sW23Z!s73^!sy>4wO1S4y!st+z!sR<9O1S4{!sM&|!tt?8O1S4}!sy+~!t^3c!s73e!s73g!s73j!s73l!s73n!s73p!wZ%50!s:-r!s:&1!s:-t!s:&2!s:-!wK%S5!uX82Q12!vV%54O!#bq'55!v1>!sO06!sO<2Q4y!sO-7!w~?!sO/8!sO&!#\|;!s$;S59O2S5:O2S5;!#Lo25;!#Lo?qQ5:Q42Q4rQ59!#T/&@O2S5<!#S}\@Q4gO3eS5=O2S5>!#[m1GO!#i2$S5?g01>;S5@f\f:fVQ4!$'$$[fV!#l+0\O3S5AO3!sD'g01?^S5B!sI1O3Q2=Q1[Q5AO2O3f[!#JS$!#?p;;Q4dfW!#?p4!#rw&W!#<j7e!#NI%LO2O3S5C!#;U,;Q1IO3S5D!#81,EQ1?f]Q1D!$JW$!#uL53Y!$]d+3Y!$]d$5EO2S5F!sb%5E!sb=]!sb-]!sb&GO2S5H!sb&G!sb=b!sb-b!sb&IO2S5J!sb&I!sb=d!sb-d!sb&KO2S5L!sb&K!sb=f!sb-f!sb&MO2S5N!sb&M!sb=i!sb-i!sb&OO2S5P!sb&O!sb=k!sb-k!sb&QO2S5R!sb&Q!sb=m!sb-m!sb&SO2S5T!sb&S!sb=o!sb-o!sb&UO2S5V!sb&U!sb=q!sb-q!sb&WO2S5X!sb&W!sb=s!sb-s!sb&YO2S5Z!sb&Y!sb=u!sb-u!sb&[O2S5\!sb&[!#=`%g01A3S5]!$#=$S5^!#4[Bi2V2r!#=n$V!#JG?<Q4ifX!}U=X!#GA:?f<!#@+$5_O3S5`!}X-A!}X&a!ul23!x:$bQ1?f^!s3$!v643ZO2S5c!sH&Z!sH7^O2S5d!sH&^!sH7cO2S5e!sH&c!sH7eO2S5f!sH&e!sH7gO2S5g!sH&g!sH7jO2S5h!sH&j!sH7lO2S5i!sH&l!sH7nO2S5j!sH&n!sH7pO2S5k!sH&p!sH7rO2S5l!sH&r!sH7tO2S5m!sH&t!sH7vO2S5n!sH&v!z2&Q5]!$+<$S5o!z,C!z#%!#GEF`!#GEC`!#OGV>Q4ifZ!{,=Z!{,=>!#r0%S5pQ1`Q!zt/!zj%`!zj4!z`%`!z`4!zV%`!zV4!zL%`!zL4!zB%`!zB4!z8%`!z84!z-%`!z-4!y|%`!y|4!yr%`!yr4!yh%`!yu&q!sA0l!sA&!yn$r!sA0m!sA&!yg$s!sA0n!sA&!y`$t!yV+>!yV%u!yTA!#S,6?Q4if[!#S,4!x?'[!#S1:?f?!#4F%vO3S5w!sD-K!#4F%x!s:,!$0?$SO2S5yQ1?fa!#4F61!#4F%z!sH&Z!sH7^O2S5{!sH&^!sH7cO2S5|!sH&c!sH7eO2S5}!sH&e!sH7gO2S5~!sH&g!sH7jO2S60!sH&j!sH7lO2S61!sH&l!sH7nO2S62!sH&n!sH7pO2S63!sH&!s3$4!sK5rO2S65!sK&!s3$6!sK5tO2S67!sK&!s3$8!sK5vO2S69!sK&!s3$:!yz+?f1O3S6;!yxC!#4JDd!#4JCd!$5QR4if]!#XQ4!{'']!#4D7!}8$B!#4D&6<!sA,3L!{$%6=!v?04!{$%6>Q1?fd!{$74!{$%6?!sH&Z!sH7^O2S6@!sH&^!sH7cO2S6A!sH&c!sH7eO2S6B!sH&e!sH7gO2S6C!sH&g!sH7!{$$D!sH&j!sH7!{$$E!sH&l!sH7!{$$F!sH&n!sH7!zs$G!sH&p!sH7!zp$H!sH&!s3$I!sK5!zp$J!sK&!s3$K!sK5!zp$L!sK&!s3$M!z}+Bf4O3S6N!z}C!y5+mQ1?fC!y5+O!y5-M!y5&P!tO05!y5&QQ1?fe!y575!y5&R!sH&Z!sH7!y5$S!sH&^!sH7!y5$T!sH&c!sH7!y5$U!sH&e!sH7!y5$V!sH&g!sH7!y5$W!sH&j!sH7!y5$X!sH&l!sH7!y5$Y!sH&n!sH7!y5$Z!sH&p!sH7!y$$[!sH&!s3$\!sK5!y$$]!sK&!s3$^!sK5!y$$_!sK&!s3$`!y5+Cf5O3S6a!y3A!#52Dh!#52Ch!#buH4nQ1?fE!z>+b!uD08Q!#b>$!zE$c!sA3!zE$dQ1?fh!zE78!zE&e!sH&Z!sH7!zE$f!sH&^!sH7!zE$g!sH&c!sH7!zE$h!sH&e!sH7!zE$i!sH&g!sH7!zE$j!sH&j!sH7!zE$k!sH&l!sH7!zE$l!sH&n!sH7!zE$m!sH&p!sH7!z8$n!sH&r!sH7!z5$o!sH&!s3$p!sK5!z5$q!sK&!s3$r!zB+Ff8O3S6s!zBA!sv'4p!xm&t!t209!xm&uQ1?fi!xm79!xm&v!sH&Z!sH7!xm$w!sH&^!sH7!xm$x!sH&c!sH7!xm$y!sH&e!sH7!xm$z!sH&g!sH7!xm${!sH&j!sH7!xm$|!sH&l!sH7!xm$}!sH&n!sH7!xm$~!sH&p!sH7rO2S70!sH&r!sH7tO2S71!sH&!s3$!sK6vO2S73!sK&!s3$4!xm+Gf9O3S75!xk?!#4/Dl!#4/Cl!#o~K;!#3l,76!uB0<!y}%77Q1?fl!y}7<!y}%78!sH&Z!sH7^O2S79!sH&^!sH7cO2S7:!sH&c!sH7eO2S7;!sH&e!sH7gO2S7<!sH&g!sH7jO2S7=!sH&j!sH7lO2S7>!sH&l!sH7nO2S7?!sH&n!sH7pO2S7@!sH&p!sH7!y}$A!sH&r!sH7!yp$B!sH&t!sH7!ym$C!sH&!s3$D!yz+Jf<O3S7E!yz?!st-=!xT&FQ1?fm!xT7=!xT&G!sH&Z!sH7!xT$H!sH&^!sH7!xT$I!sH&c!sH7!xT$J!sH&e!sH7!xT$K!sH&g!sH7!xT$L!sH&j!sH7!xT$M!sH&l!sH7!xT$N!sH&n!sH7!xT$O!sH&p!sH7!xT$P!sH&r!sH7!xT$Q!sH&t!sH7!xG$R!sH&!s3$S!xT+Kf=O3S7T!xR=!#3NDp!#3NCp!#3NK?!y]&UQ1?fo!y]7@!y]&VQ1?fp!y]7@!y]&W!sH&^!sH7!y]$X!sH&c!sH7!y]$Y!sH&e!sH7!y]$Z!sH&g!sH7!y]$[!sH&j!sH7!y]$\!sH&l!sH7!y]$]!sH&n!sH7!y]$^!sH&p!sH7!y]$_!sH&r!sH7!y]$`!sH&t!sH7!yP$a!sH&!#bq-Nf@O3S7b!yZ=!so-A!x,&cQ1?fq!x,7A!x,&d!sH&^!sH7!x,$e!sH&c!sH7!x,$f!sH&e!sH7!x,$g!sH&g!sH7!x,$h!sH&j!sH7!x,$i!sH&l!sH7!x,$j!sH&n!sH7!x,$k!sH&p!sH7!x,$l!sH&r!sH7!x,$m!sH&t!sH7!x,$n!sH&!x,/OfAO3S7!#gx9!~_Gt!~_Dt!~_LC!y6&pQ1?fs!y67D!y6&qQ1?ft!y67D!y6&r!sH&c!sH7!y6$s!sH&e!sH7!y6$t!sH&g!sH7!y6$u!sH&j!sH7!y6$v!sH&l!sH7!y6$w!sH&n!sH7!y6$x!sH&p!sH7!y6$y!sH&r!sH7!y6$z!sH&t!sH7!y6${!sH&!y6/RfDO3S7|!y6;!sm-E!wa&}Q1?fu!wa7E!wa&~!sH&c!sH7eO2S80!sH&e!sH7gO2S81!sH&g!sH7jO2S82!sH&j!sH7lO2S83!sH&l!sH7nO2S84!sH&n!sH7pO2S85!sH&p!sH7rO2S86!sH&r!sH7tO2S87!sH&t!sH7vO2S88!sH&!wa/SfEO3S89!w_9!}oEx!}oDx!}oLG!xj%8:Q1?fw!xj7H!xj%8;Q1?fx!xj7H!xj&<!sH&e!sH7!xj$=!sH&g!sH7!xj$>!sH&j!sH7!xj$?!sH&l!sH7!xj$@!sH&n!sH7!xj$A!sH&p!sH7!xj$B!sH&r!sH7!xj$C!sH&t!sH7!xj$D!sH&!xj/VfHO3S8!#Hn7!sk0I!w=&FQ1?fy!w=7I!w=&G!sH&e!sH7!w=$H!sH&g!sH7!w=$I!sH&j!sH7!w=$J!sH&l!sH7!w=$K!sH&n!sH7!w=$L!sH&p!sH7!w=$M!sH&r!sH7!w=$N!sH&t!sH7!w=$O!sH&!w=/WfIO3S8PO!}#X|!}#D|!}#LK!xF&QQ1?f{!xF7L!xF&RQ1?f|!xF7L!xF&S!sH&g!sH7!xF$T!sH&j!sH7!xF$U!sH&l!sH7!xF$V!sH&n!sH7!xF$W!sH&p!sH7!xF$X!sH&r!sH7!xF$Y!sH&t!sH7!xF$Z!sH&!xF/ZfLO3S8[O!|[AM!vq&\Q1?f}!vq7M!vq&]!sH&g!sH7!vq$^!sH&j!sH7!vq$_!sH&l!sH7!vq$`!sH&n!sH7!vq$a!sH&p!sH7!vq$b!sH&r!sH7!vq$c!sH&t!sH7!vq$d!sH&!vq/[fMO3S8eO!|7Up+01A!|:C!sK$!|=@S8f!|@/O!x'&gQ1?p+01@!x-7P!x-&h!sK&!#JG%8i!sN5!x4$j!sN,!s6$k!sN5!x:$l!sN,!s6$m!sN5!x@$n!sN,!s6$o!sN5!xF$p!sN,!s6$q!sN5!xL$r!sN,!s6$s!sN5!xR$t!sN,!s6$u!sN5!xX$v!sN,!s6$w!x^+^fPO3S8x!|O@Q!vm&y!sm&B!s6&z!t=2Q!vm&{!sN,!s6$|!sN5!vm$}!sN,!s6$~!sN5nO2S90!sN,!s6$1!sN5pO2S92!sN,!s6$3!sN5rO2S94!sN,!s6$5!sN5tO2S96!sN,!s6$7!sN5vO2S98!sN,!s6$9!v}+_fQO3S9:!|[XE!|[GE!|[A9;!|[/S!x#%9<!u#&D!#5A6T!w|%9=!sK&!#Hg%9>!sN5lO2S9?!sN,!s6$@!sN5!w|$A!sN,!s6$B!sN5!w|$C!sN,!s6$D!sN5!w|$E!sN,!s6$F!sN5!w|$G!sN,!s6$H!sN5!w|$I!sN,!s6$J!x4+bfTO3S9K!|1>U!vC&L!sk&F!s6&M!t;2U!vC&N!sN,!s6$O!sN5!vC$P!sN,!s6$Q!sN5!vC$R!sN,!s6$S!sN5!vC$T!sN,!s6$U!sN5!vC$V!sN,!s6$W!sN5!vC$X!sN,!s6$Y!vS+cfUO3S9Z!{_VI!{_GI!{_B[!{_/W!wU&\!t}&H!#=X6X!wR&]!sK&!#F{%9^!sN5!wR$_!sN,!s6$`!sN5!wR$a!sN,!s6$b!sN5!wR$c!sN,!s6$d!sN5!wR$e!sN,!s6$f!sN5!wR$g!sN,!s6$h!wb+ffXO3S9i!{5<Y!uq&!#;o&J!s6&!#;o2Y!uq&l!sN,!s6$m!sN5!uq$n!sN,!s6$o!sN5!uq$p!sN,!s6$q!sN5!uq$r!sN,!s6$s!sN5!uq$t!sN,!s6$u!v%+gfYO3S9v!zcTM!zcGM!zcBw!zc/[!w'&x!t{&L!#Ds6\!w$&!#<z&!#E'%9z!sN5!w$${!sN,!s6$|!sN5!w$$}!sN,!s6$~!sN5tO2S:0!sN,!s6$1!sN5vO2S:2!sN,!s6$3!w8+jf\O3S:4!z9:]!uG%:5!sg&N!s6&!$@C2]!uG%:7!sN,!s6$8!sN5rO2S:9!sN,!s6$:!sN5!uG$;!sN,!s6$<!sN5!uG$=!sN,!s6$>!uW+kf]O3S:?!ygRQ!ygGQ!ygA:@!yg/_!vY&!#<h&!#F,$!uF/5q!sA&!#Ay%:!#='/5r!sD,!vR$C!sD0s!sD,!vH$!#=?/5t!sD,!v>$E!v>+nf`O3S:F!xm56!#Bx&R!t]&G!sy/66!sD,!t]$!#=`/68!sD,!t]$!$>e/6:!sD,!t]$!#=t+ofaO3S:K!wsPU!wsGU!wsBL!ws/c!ui&M!tw&!#AE$!u:0!#@0&!#=c%:N!sD0K!sD,!uv$!#?9/6M!sD,!uv$P!uv+rfdO3S:Q!wS4!#;s&V!t=&R!sw0^!sD,!t=$!#?X/6`!sD,!t=$T!t=+sfeO3S:U!w3NY!w3GY!w3BV!w3/g!uI&W!tu&!#<q$!u80!#9y&!#9a%:X!sD0r!sD,!uV$!#A-+vfhO3S:Z!vk17!#5f&Z!su&[!su/74!sD,!su$\!su+wfiO3S:]!vKL]!vKG]!vKB^!vK/k!u%&!#@~&!#8Y$!u60D!sA&!#5s&!$Ap+zflO3S:a!v'0S!sU&!$]~$S:b!sU+{fmO3S:c!ucJa!ucGa!ucBd!uc/o!ta&!#BC&!$YD$!tn+~fpO3S:fg01BHS:g!tsGd!tsG!$R2>fqQ:g!t/>c!t/4!#cA%r!%f64:h!x#/1?frQ3EO2Q3HO3S:i!t_,cfr!t_4!xl$g01BbS:j!tV5b!tV2S:!%1X+q!tY&!si$!sG,l!t\2q!$[|$:m!t_&n!t_,bfqO2S:o!&K;%!zH%1zO3S:pO2S:qO2g01C=S:rQ1^Q!tJ,p!#6L$?!tI2sQ:lp+01PQ!sW&s!sW/@Q4i!sW0Q:l!z\$6O6Q:jQ:nQ:q!%'X'!sX%!u1%t!s9$>!%'^$3H!%'^':u!sU'!%+t9!t='!%+w5Q:uQ4]!&A71!sU,!%s@0!sL'!vs&!t<>]!t<9S:v!s]0f0!s<%wO3i2W1l!uG$WQ!&M\%!%cX&!%E}&!sc2!t{,]!t{+f0!&C4$O!%F<'Q2=!t{4!u\6!%?m'!se'2!%C=%+01EO6Q25p+01X!s[%+01YO2O6Q:tfwO6Q:mfi!x'&oQ:pQ3R!$}Z$f0g01DJO3S:x!%&0,Sf1O3S:y!s9-@f1!%'7/U!s62W!s62Z!s62^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!%&sAS:zQ!}g+tf!s8$!#K,&ef!xC$!#6P$!vd%2O3S:|Q4]!s6%Q3R!sd,vf0O2S:!#KC&g!%L?$i2X2r!%vl$Xfef3f0O!&I1$U!&HT$!wV-2!wV2!s61W!s62Z!s62^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!wVD~!v203O3S;!%2b-Uf3!v52!s61Z!s62^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!v5@S;!&QN,vf4O2S;!#Bb&g!&Ug$!zc,@f4O3S;3!zc'@Q!zc/x!zc$;!#C&&i!%S|,X!#7y&I!#8C-!sN&Q3@!sO+0g01E]S;5!#8~+h!$MU&p+01fO4Q!$&b$@O2S;6fkO6f5!{_<Uf4!x@2!s61Z!s62^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!x@B!%h|-Uf5O3S;!%h{-Wf5!u{2!s61^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!u{>S;9Q!zU-6O2S;!#R7&if6!{;1Uf6O3S;;!{;'UQ!{;/z!{;%!zK'k!{;7!s@$HQ3UO2S;=!{H5k!sA$!#@o';>!s_0\!s_&?Q!s?2j!s?&@!s?$!s~$;@O2Q;!sD$S!tx$!%F'7UO3S;A!xs/!s:&B!xt/!s:&C!xx/!s:&D!x|/!s:&E!s:-E!s:&F!s:-a!s:&G!s:,2:!s:&!%i3-c!s:&!%i3-e!s:&!%i3-g!s:&!%i3-j!s:&!%i3-l!s:&!%i3-n!s:&!%i3,3p!s:&!%i3-r!s:&P!s:-t!s:&!vr/v!s:&R!%gu-;S!z==TO2S;!x'$V!%Ar2;V!%Ar>;AQ;UQ42Q;BQ;T!%Ar&!sp$W!%Ar\U!%fy$S;XO2O6Q;=f~!yT3!yF0@!uf&Y!s@$!yL$!y>/4u!sF$!s7-v!s73x!s7+!yc%!yU/4z!sT3|!s73~!se,!y>$!y0%!xz%!xl%!x^%!xP%!xB%!x4%!w~%;R!ss,55!t+256!s737!s738!s7&!%G]QS;ZO2S;[O2S;\O2S;]!xl4]!xlC\!s/$YQ;[!xu'ZQ!xj%!xl]!%G`$;^!%lj$?fy!yi&_f8!xv4!x\-;F!ux&S;`O2S;a!uD4a!uD=!u2%`!u2$!u-[5]O3eO2S;bO6f7!#=|;Wf6!#8o/Z!s62^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!#:o?c!uf07O3S;d!ui07!ui2!s61c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!&/K<;eQ!#<r,8O2S;f!#<r'8!#=X0Wf8O3S;g!#=X&WQ!#=X-|!#=X$!$4b&m!#=X;JQ3WO2S;i!#=X4m!sA$!#=X+j!s_0^!s_&kQ!s?2l!s?&l!s?$!#=X$lO2Q;kp!#h1$W!#=X9WO3S;m!s:-U!s:&n!xu/!s:&o!xv/!s:&p!xz/!s:&!%]U-E!s:&!%]U-a!s:&!%]U,2:!s:&!%]U,3c!s:&u!s:-e!s:&v!s:-g!s:&w!s:-j!s:&!#V?-l!s:&!#V@-n!s:&z!s:-p!s:&{!s:-r!s:&|!s:-t!s:&}!s:-v!s:&~!#=X-<0!z;:<1O2S<!s0$3O2S<4!#5O2<4!#7m?mQ<3!s/$nQ<2Q42Q;oQ<1!#=d&WO2S<5!#7x^W!#=f%<6!#=f$ip!$9k$!ye1!yW0@!uw%<7!s@$!y]$!yO/4u!sF$!s7-v!s73x!s7+!yt%!yf/4z!sT3|!s73~!se,!yO$!yA%!y3%!x}%!xo%!xa%!xS%!xE%!x7%;!#Tk,55!t+256!s737!s738!s7&!#=iOS<8O2S<9O2S<:O2S<;O2S<<!x}4<!x}C;Q41Q<7Q<:!y-'9!y-'8Q!x{'!x}]!#=w$<=!#=w&{!y|&>f:!y+4!xj-;r!v-$S<?O2S<@O2S<A!uR4A!uR@nQ<@!u@'?!u@&!u<[!#>,&<BO6f9!#>,;Z!%lS$!s6+^!s62c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!#;2<<!#NB/f9O3S<!#NA/f9!uW2!s61e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!uW:S<EQ!#<{,!|U$F!#<{':!#=a0Zf:O3S<G!#=a&ZQ!#=a-~f0O2S<H!sd&o!#=a-fif;!yI<^f!&8'0c!s62e!s62g!s62j!s62l!s62n!s62p!s62r!s62t!s62vf:!v`@!#S3-^f;O3S<!#S2-cf;!uE2!s61g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!uE8S<KQ!x?-<O2S<!$CT&of<!x}1^f<O3S<M!x}'^Q!x}-p+01A!y$%!$Cm%21!y$0gf=!y$<cf<!vQ2!s61g!s62j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!vQ:!&Ah/f=O3S<!#WZ-ef=!u32!s61j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!u36S<QQ!wv1>O2S<R!wv+>!x_1cf>O3S<S!x_'cQ!x_2C!x_%!$H-%23!x_0ef?!x_<ef>!vB2!s61j!s62l!s62n!s62p!s62r!s62t!s62v!s6%!vB8U!tv0?O3S<V!ty0?!ty2!s61l!s62n!s62p!s62r!s62t!s62v!s6%!ty4S<WQ!wR1@O2S<X!wR+@!x;1ef@O3S<Y!x;'eQ!x;2E!x;%Z!sg&5!x;0cfA!x;<gf!%~C1!s62l!s62n!s62p!s62r!s62t!s62vf!%|48S<[!td0AO3S<\!tg0A!tg2!s61n!s62p!s62r!s62t!s62v!s6%!tg2S<]Q!w-1BO2S<^!w-+B!wo1gfBO3S<_!wo'gQ!wo2G!wo%!$9d%27!wo0afC!wo<jfB!uv2!s61n!s62p!s62r!s62t!s62v!s6%!uv4a!tR0CO3S<b!tU0C!tU2!s61p!s62r!s62t!s62v!s6%!tU0S<c!vb2DO2S<d!vb+D!wK1jfDO3S<e!wK'jQ!wK2I!wK%!#XU%29!wK0_fE!wK<lfD!ud2!s61p!s62r!s62t!s62v!s6%!ud2g!t@0EO3S<h!tC0E!tC2!s61r!s62t!s62vf!&dE2S<i!v>2FO2S<j!v>+F!w#1lfFO3S<k!w#'l!w#3K!w#%!$Sk%2!&O]-Xf]fG!w#<nfF!uR2!s61r!s62t!s62v!s6%!uR0!#Tk-nfGO3S<!#[C-pfG!t12!s61t!s62v!s6%!t1+S<o!ur2HO2S<p!ur+H!v[1nfHO3S<q!v['n!v[3M!v[%!$C7%2=!v[0[fI!v[<pfH!u@2!s61t!s62v!s6%!u@-!&;v-pfIO3S<!#]F-rfI!sw2!s61v!s6%!sw&S<u!uN2JO2S<v!uN+J!v71pfJO3S<w!v7'p!v73O!v7%!$Vl%2?!v70YfK!v7<rfJ!u-2!s61v!s6%!u-+!#^~-rfKO3S<!#^}-tfK!se2K!se+S<{!u&2LO2S<|!u&+L!uk1rfLO3S<}!uk'r!uk3Q!uk%~!sg&A!uk0WfM!uk<tfL!tt2L!tt,=!$0|-tfMO3S=!sc/vfM!sS&S=2!t^2NO2S=3!t^+N!uG1tfNO3S=4!uG't!uG3S!uG$=!$X|%2C!uG0UfO!uG<vfN!tb+!&m1-vfOO3S=7Q2w!t72PO2S=8!t7+P!tx1vfPO3S=9!tx'v!tx3U!tx%!$$~%2E!tx0SfQ!tx3w!#i%/bfQO2S=;!s8$>!#iz,2EfR!so+0S=<!s]/26!s]%=Q!s>2D!s>%>!s>$=Q1<Q=>O2Q==p+01mfQ!#iv7fQO3S=?!s9-U!s9%@!s9-W!s9%!#zU-Z!s9%!$$t-^!s9%!#YW-E!s9%!#YW-afQ!z3/2:!s613c!sY%!$%9-e!s9%!$%8-g!s9%!$%7,3j!s9%!$%6-l!s9%!#U$-n!s9%!#U$-p!s9%!$%3-r!s9%!$%2-t!s9%!$%1-v!s9%N!#F'5!s$7!#`|2!so,SfSO3S=!#Q0-U!s9%!#Q0-W!s9%!x,/Z!s9%!#|p,3^!s9%S!s9-E!s9%!'&p,3afS!wL2S!wL2!sY$!#MC0!s9$!#MC0!s9$W!s9-j!s9%!''1,3l!s9%Y!s9-n!s9%Z!s9-p!s9%!#IZ-r!s9%!#IZ-t!s9%]!s9-v!s9%^!wLL~Q40g01F9S=!''|-SfUO3S=!''{,3U!s9%!#F_-W!s9%!#F_-Z!s9%!#y+-^!s9%!#y+-E!s9%e!s9-afU!wK2U!wK2!sY$f!s9-e!s9%!#D--g!s9%!#D--j!s9%i!s9-l!s9%j!s9-n!s9%k!s9-p!s9%l!s9-r!s9%!#AY-t!s9%!#AY-v!s9%o!wKJf!'iM&!#i0&!#i&CfQ!#q>%=pO2O6Q=;p+01Y!#5+1!#4w/@!}U%q!s?$@!s+$!#4p,4u!#4#04v!s62x!s6'!#5;$!#5--4z!sR2|!s62~!sb+E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!$5c,55!t&156!s627!s628!s6%!wNH!s$3!#4Q5!#4D/@!|z%r!s?$P!s+$!#4=,4u!#3L04v!s62x!s6'!#4`$!#4S-4z!sR2|!s62~!sb+U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^Q!vq/S!vq2!s617!s628!s6%!vqZ!vh$!#3q$!#3d/@!|B%s!s?$a!s+$!#3],4u!~l14v!s62x!s6'!#4$$!#3s-4z!sR2|!s62~!sb+f!s+$g!s+$h!s+$i!s+$j!s+$!~z$!~m%!~`%!~S%=!#zl,55!t&156!s627!s628fU!vk\!#3>W!#wW$=t!#wW%p+01T!#Aa$ufR!#3G2!#3-,=D!tt+!{~7!{e-=T!sP-!x]/!xD-=e!sJ+!u<X!#wW&=vO6i2Y3Hi!'mb$Yf0O1n20010!s#$211000!s'$!sFP1!sF~!sF~!sF~!sF~!sFo!s+$XQ:oep+01YO4!s$'i2Z2K!#Jb$Zi2[3W27!s3$[!'tL$n21!y&%1012!t'&!sF$Ui2\3W!+#@%\!sS+1!sS;]3W!+#s%]!sSE^3W!+$N%^!sSE_3W!+%%%_!sSE`3W!+%\%`!sSEa3W2!'@P$a!sSEb3W2!s3%b!sSEc3W19!s3$c!sSEd3W18!s3$d!sSEe2W!t#%e!sR'0!sR<f3W8!'U}$f!sSEg2W!v&%g!sREh2W!w'%h!sREi3W1!s3%i!sSEj2M!xY%j!v$C!s+$V!sx712@!sL$2129i2k2T!''9$ki2l2K!u,%li2m2V!s2%m!t8+!{o<n2M!sR%n!wfEo2r!sR%o!tjEp3S1!tk%p!sY$Sf0O1Q4\g01FX!$sd$G!$1|&!'4,+Q!'0~$?p,1af5f4f3p,2Hap!'l+$!+1t$!',kB@Q3:!'51&O!',k>1!',q31Q!'c\$!',Y3=w!',Y+=w!',Y+=!'6C'!'`B<AQ54O1S=y!&bP+=y!&bP$=zO2!'^j'H6S={p,1aO1O2S=|!sv=3!sv$}!sv-}!sv&~!sv-I@S>0!sv+>!%7Z/4eQ4_!t/5!'C|'!s>2!'<D'!&zw$@!'&A&!s$'!xP$!'/<@AQ3?!'2I=!w#$O3S>2!'1J>!uw$!vg$O3S>3O2Q=|O3S>4!sO9}!sO&5O2Q>1O3S>!&4_,4j!uy$S>7!sc2!'NO$QO3S>8!sA2!'<C$VO3S>9Q!'2/$!uy1!%%8Ef!%8ACfQ!%b9C!w#6CQ3?fK!w#6>2!s=,!t7%!vN%!v'%!uu%!u`%>9!xO&C!xO3!t=,!'16,1Q>2!'1681?f1Q!wf+!s>3!wU'!s>,3F!zM51!wO,!s>2!wL+!t|&Df1!t|/!wJG!%7pCfU!wJC!sw1FQ3?fN!wD43Q>2!s=,!u@24!vA:4!vA74l!vA54!vA:4!vA4Gf4!vA1!sT-5!tU:5!tU8m!tU55!tU:5!tU4Hf5!tU,!wnG!%8SCfY!%kMK7!u^:8!u^7!&Hh$EO2!ue58!ue:8!ue4Kf8!ue/!sR-9!{l8N!t;59!t;:9!t;4Lf9!t;'!vxG!%9$Cf]!vxL;!uD75_!uD5<!uD:<!uD4Of<!uD,!sP-=!w[:=!t$:=!t$4Pf=!%0m%!vDF!%9aCfa!vDI5v!u&5@!u&74^!t{/Sf@!t{'!s_-A!uc:A!uc4TfAO!'?'Ie!uaDe!y#LC!']9$>:!tr5D!'R'$>;!tu/WfD!'>73E!uC4XfEO!'=^Gi!uADi!uALG!tU4[!#~q$!'=,&\!$~P$4ofTQ!%z1$@O2Q!'220I!'22+g01JJ!#Fk$g01JoS><O!'79$d!#G%%><O2S>=Q1aQ><!+D/'>>!sM%>=Q>>!u{Go!u{Do!u{C>=g01L9!sv%h!so%!'V'/gff!#I$$!#Ho&Mp,1af9f5fEfAfQf0OB!tz-!tq3NQ=xfi!to'S>?!#@D,4d!s@,!|-0e!%8~5!sQ$!%;Y2!uM$3!''H$MUS>@fN!'LC0O!#F->OQ>2fj!tj,A!tj/i!s@,!tj0j!tj7j!tj?Q>@fO!'N&Tr!xKDr!%F~@>B!#Du9QQ>2fl!un,C!un1l!unMl!unCQ!'N$<RQ>2f!%E%+>D!s@+1Q4i!s@,!tT/!'N'2!tT%m!tTCRf!'M~Kv!w<Dv!w<BE!#Dg3TQ>2fo!u`,F!s@+3Q4i!s@,!w60l!u`7p!u`CUf!'Mu1!'Mk2!sn%q!snCVf5!#7-Hz!vNDz!vNBG!#71'!'M_2!tz%s!tzCY!'MZ0Z!%6i$>HQ4o!s<,m!#7i'eQ>HfAQ3@Q5!$cE$!'M_6!'M=$!'M/$4t!$2m&>IO2S>J!#jg2>J!$z4>4rQ>IQ5<!$c,Z@Q>@!#jT$>KO6Q5?Q5@f|f:fv!'DY+v!'DY0|O3S>LO!'DY&vQ!'DT/|!'DT,>!$6f${f!'DTEw!xR,!#35&!%Q=&w!{%1!'D?$!'D14}!'D13!'Ce$}!'Ce3!'CA$}!'CA3!'Bu$}!'Bu3!'BQ$}!'BQ3!'B,$}!'B,3!'Aa$}!'Aa3!'A=$}!'A=3!'@q$}!'@q3!'@M$}!'@M3!'@%$}!'@%3!'?]$}!'?]3!'?9$}!'?9&!'?$D!yA$!'>zEx!w{=x!w{2`Q!'6^7~!&ZW3!'6^$~!&O63!'6^$~!&D]3!'6^$~!&:t3!'6^$~!&1o3!'6^$~!&$R3!'6^$~!%x13!'6^$~!%pd3!'6^$~!%j;4k!s>&!%e^1!'6[$~!%ai3!'6X$~!%^\3!'6U$~!%\7&!'<vK!&4w$!';m:z!wx=z!wx2!';X8p!$wB$!w{7!sA&!w~7!sA&!x%7!sA&!x+7!sA&!x/5!&6a05hQ!&6J05iQ!&6305jQ!&5t05kQ8!';A2!&5F05mQ!&5/05nQ8wO3Q!':o[{!wA4!':o'{!wA2w!s+$!':I,5!&5[,!wA3z!sA,!wA3!&5i,!wA3|!sA,!wA3!&5w,!wA3~Q!&6}060Q!&6f061Q!&6O062Q!&68063Q!&5y065Q!&5b067Q!&5K069Q99O3Q!'86C9;!'7,8}!wA4!'7,'}!wA1!'6p$!'6b-6>!v,&E!wA46!&43,!wA26@!sA,!wA26!&4A,!wA26B!sA,!wA26!&4O,!#4h16DQ!&5}06EQ!&5f06FQ!&5O06GQ!&5806HQ!&4y06JQ!&4b06LQ9JO3Q!'4\F!'4G$!'49-6Q!u5&F!vd5!&3L,!vd3S!sA,!vd3!&3Z,!vd3U!sA,!vd3!&3h,!vd3WQ!&6606XQ!&5w06YQ!&5`06ZQ!&5I06[Q!&5206]Q!&4s06_Q9YO3Q!'23A9[f0Q!'0m$!'0X-6!#6J&I!vd5!&1V,!vd3f!sA,!vd3!&1d,!vd3h!sA,!vd3i!sA,!vd3j!sA,!#<716kQ!&5'06lQ!&4l06mQ!&4U06nQ!&4>06oQ!&4#06qQ9hO3Q!'-_D!'-Q-6u!tt&J!vf5v!sA,!vf3w!sA,!vf3x!sA,!vf3y!sA,!vf3z!sA,!vf3{!sA,!vf3|Q!&5h06}Q!&5Q06~Q!&5:070Q!&4{071Q!&4d073Q9uO3Q!'+X?9wf0Q!'':-7!&/m&M!vf478!sA,!vf279!sA,!vf27:!sA,!vf27;!sA,!vf27<!sA,!vf27=!sA,!vf27>!sA,!#Cb17?Q!&5107@Q!&4r07AQ!&4[07BQ!&4D07CQ:3O3Q!'%NH7!%+r&N!vh5G!sA,!vh3H!sA,!vh3I!sA,!vh3J!sA,!vh3K!sA,!vh3L!sA,!vh3M!sA,!vh3NQ!&6B07OQ!&6'07PQ!&5l07QQ!&5U07RQ:>O3Q!'#b=!&40,7!#8L&P!vh5!#8L&Q!vh5W!sA,!vh3X!sA,!vh3Y!sA,!vh3Z!sA,!vh3[!sA,!vh3\!sA,!vh3]!sA,!#K917^Q!&6A07_Q!&6407`Q!&6#07aQ:EO3Q!&|zF7!#IS&R!vU5d!sA,!vU3e!sA,!vU3f!sA,!vU3g!sA,!vU3h!sA,!vU3i!sA,!vU3j!sA,!vU3kQ!&8907lQ!&8+07mQ!&7w07nQ:JO3Q!&{J;!&6\,7!&2&&T!vU5!&;G&U!vU5r!sA,!vU3s!sA,!vU3t!sA,!vU3u!sA,!vU3v!sA,!vU3w!sA,!vU3x!sA,!#RB17yQ!&8m07zQ!&8`07{Q:PO3Q!&xsD7!#KM&V!vB5~!sA,!vB280!sA,!vB281!sA,!vB282!sA,!vB283!sA,!vB284!sA,!vB285!sA,!vB286Q!&:r087Q!&:e088Q:TO3Q!&wT9!&9J,8!#;u&X!vB48!#;u&Y!vB5<!sA,!vB3=!sA,!vB3>!sA,!vB3?!sA,!vB3@!sA,!vB3A!sA,!vB3B!sA,!#X}18CQ!&;[08DQ:YO3Q!&u6B8!#<P&Z!v/5G!sA,!v/3H!sA,!v/3I!sA,!v/3J!sA,!v/3K!sA,!v/3L!sA,!v/3M!sA,!v/3NQ!&=m08OQ:\O3Q!&t$7!&<R,8!#NQ&\!v/5!#NQ&]!v/5S!sA,!v/3T!sA,!v/3U!sA,!v/3V!sA,!v/3W!sA,!v/3X!sA,!v/3Y!sA,!#_:18ZQ:`O3Q!&qs@8!#<s&!'xo48]!sA,!ut3^!sA,!ut3_!sA,!ut3`!sA,!ut3a!sA,!ut3b!sA,!ut3c!sA,!ut3dQ:bO3Q!&pv5!&?t,!&oZ'!'tI4!&oP'!'n>4!&oC'!'n74!&o6'!'n04!&o%'!'n%4!&nt'a!ut5r!sA,!ut3t!sA,!ut3v!sA,!#e%$!&n>>!&n4'b!ua5{!sA,!ua3}!sA,!ua2!&me'b!ua4!&mX'b!ua4!&mK'b!ua4!&m>'b!ua4!&m1'b!ua'!&lzYe!&DrF!$1LI!&lm'!'li4!&lc'!'fS4!&lV'!'fL4!&lI'!'fE4!&l<'!'f>4!&l/'e!vp5G!sA,!vp3I!sA,!vp&!&k^;!&kT'f!uD5N!sA,!uD3P!sA,!uD3R!sA,!uD3T!sA,!uD3V!sA,!uD3X!sA,!uD&!&jOVi!y4G!$5?I!&jB'!'e#4!&j8'!'_14!&j''!'_&4!&iv'!'^{4!&ii'!'^t4!&i\'i!vS5g!sA,!vS&!&i@9!&i6'j!u#5l!sA,!u#3n!sA,!u#3p!sA,!u#3r!sA,!u#3t!sA,!u#&!&h>Tm!xRGm!xRJ!#JW&!']C4!&h#'!'Wf4!&gr'!'W_4!&ge'!'WX4:!%tZ,!v62!&gK'm!v6'!&g<8!&g2'n!tb4!&f}'n!tb4!&fp'n!tb5;!sA,!tb3=!sA,!tb&!&fGQ21!wpF21!wpI!&f:&20!uq4!&f:&21!#{$4r!sA,!#{'2s!sA,!#{-2t!sA,!uq&!&ez=22!tE4!&ew&22!&_548!sA,!tE2!&eq&22!tE+!&ebO25!w6G5!w6J!#IU%2!+$&%>!#nG0!#9s%25!uW5K!sA,!uW3M!sA,!uW&!&eC;26!t$$S>!&fZ0^!sD,tO2S>!#ot0`!sD,vO2S>PO3Q!&e7N29!v`G9!v`J!#JI%28!vB5!%I<&9!vB5r!sA,!vB&!&dp92:!uz&!#r_/!&dp&2:!uz&RO3Q!&ddL2=!uxG=!uxJ!#;R%2<!u]4!&dW&2=!u]+!&dH72>!u=&SO3Q!&d<J2!'<+F2A!u;J!#<n%2@!tx+fQ!&cvG2D!tUGD!tU>!&cvA2C!t/3!&c[&!&cF,2C!&cF82<Q!&cA52!,GV2S>T!$$0'!&cA,2<!sG,!#yU%!&c%,2BfqO2S>V!&c%+2<!&c%$>WO2S>XO2!&bK%!t,,p!#3s$?!t+2YQ>Up+020!sW'Y!#>K-aQ>2!sW2Z!sW%1]!sW'Z!sW/!&cU%!sW,Q>U!&cU&!&cW'>!&3>&:tQ!&c48!&_y&!sn$!$BL2S>[O2O2S>\!&c51>[!&br>!sz+=!$CH9Q:w!%IU%W!%Hz%>\O2!&`z$28!t\%+029!&`z8>VQ>WQ3RQ!&`k$:yQ!&]U'!&]L&2E!&]L'!&]?7!&]6&2Gf!%lD0!&]02!&Z#$;0Q!&V{'!&Vr&2G!&Vr'!&Ve7!&V\&2If!&7m5!&V\42I!&V\/Q!&VW,2H!&VW,2FO4Q!&VM9!&SV$;8Q!&Pd'!&P[&2I!&P['!&PN7!&PE&2K!t|6!&P852KQ!&P8/>]!%OB/i!&C=$>^Q!s?12<!s?&_!s?3J!s?&`!s?$!y&%`O2Q>_p+023Q3UQ!&J2%>^p!#t0$UQ!&DV%!&JD7!&J01wO2S>aO2S>bO2S>c!$IA3c!&,S?YQ>b!&DX%>aQ!&LP`!$IL'dO6Q;_Q!&Db7!&A}$;dQ!&?E'!&?<&2K!&?<'!&?/7!&>~&2M!x97!&>q42MQ!&>q/>e!x90k!&1W$>fQ!s?12>!s?&g!s?3L!s?&h!s?$!x9%hO2Q>gp!#Ai$WQ!&8]%>fp!#sD$WQ!&2p%!&8o9!&8[2!x<$iO2S>jO2S>k!x<4k!x<?<7Q>j!&2r%>i!&2r%2wQ!&;1b!xG+lO6Q<>Q!&2|7!&0Q$<DQ!&-''!&,z&2M!&,z'!&,m7!&,d&2Of!&,d@!&'K$<JQ!&%7'!&%-&2O!&%-'!&$y7!&$m'Qf!&$m@!%~f$<PQ!%|d'!%|X'Q!%|X'!%|K7!%|?'Sf!%|?@!%zJ$<VQ!%xZ'!%xN'S!%xN'!%xA7!%x5'Uf!%x5@!%vR$<\Q!%tt'!%th'U!%th'!%t[7!%tO'Wf!%tO@!%r~$<bQ!%qZ'!%qN'W!%qN'!%qA7!%q5'Yf!%q5@!%ov$<hQ!%nd'!%nX'Y!%nX'!%nK7!%n?'[f!%n?@!%m:$<nQ!%l:'!%l-'[!%l-'!%ky7!%km']f!%km@!%jz$<tQ!%j4'!%j$']!%j$'!%is7!%ig'_f!%ig@!%i-$<zQ!%hR'!%hF'_!%hF'!%h97!%h,'af!%h,@!%g^$=1Q!%g<'!%g0'a!%g0'!%f{7!%fo'cf!%fo@!%fZ$!%fM-!%fA'c!%fA'!%f47!%f$'ef!%f$I!%et6e!%et/>m!#8J/CfQO2S>nQ!s>2V!s>%o!s>3d!s>%p!s>$!#8y$pO2Q>op+02MfQQ!%X?%>np+01jfQQ!%L8%!%XP9!%X=1!%L/=!%Tt1!%L/7!%QS1!%L/^!#8j%O6Q=uQ=v!w5&!%KeJ!%L,~!%L,~!%L,~!%L,~!%L,~!%L,6>Vep+029!%L,-q2K!%JI$q!s+$!%K~C!s+$\!%DmG]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLH!%K9C!s+$f!sLHg!sLHh!sLH!%JwEr2M!y\%r!u`Ci2s2r!sR%s!s~7!%I90t2U!%I8$t!sX$Zi2u2V!#8c$u!t8+!zh?!%LWkv3Hl!tS%vf0O1Q>>g01N!-/?%!%$g5!%$c1f5f0O;!#_v,!#]5&!%$@/1!-,_:!%JF-2Q!,Pu&S>q!%JE3>r!%JE+>r!%JE+>s!%%C1g01PHS>t!uD$!#b#'5P!%I3'Q_O2S>!$d00R!#Yy%1AQ27!%IK$v!sG0T!sG,12!u=42!s;34}O1!s$<2S>w!%&\&S9S>x!%&\+!#`',!%&b8!%&K/!vu%!v8$O3S>y!%&Y2!u{4hQ>uO3S>z!s:-iQ>vO3S>{!s:-jQ>wO3S>|Q3<Q>x!%&e+!tn/Q!%%_3!%%H/>y!%%H2!t],!tO%!tA%!t3+Q!t31!s}-!%$q->y!%$q2>tf1!u\/60Q!xL161Q!x<162Q!wH&Q>x!%$t&!tD&!%#n,!%#W/>y!%#W2>tf4!tF0D!tF3E!tF3F!tF/U!%Dg-!sw&5!sw0W!sw3X!sw3Y!sw/V!%D1+Q>Gf0Q>tf7!sw0j!sw3k!sw3l!sw/Y!%BC+!sI-{!sk3|!sk3}!sk/Z!%As&!#k{Ef~!%%MC~!%9UK;Q3jO2!t{27>!t{27?!t{/]!%AR&!sG-M!sX3N!sX/^!%A&$!#nPH1C!$$CFC!uYL?Q3lO2!tn3]!tn/a!%@u$!sE-j!sE/bfAO3!u3JG!u3GG!u3LCQ3nO!}@0e!&EF$!%,R&f!%,h%}!%,h/y!%,h'qQ>}fM!%,h,!+Cp$@!t5$!%,o2qQ!%,u5!%vM'aQ!,M>02:!s72>!,NZ2>3!s7+!,P-$!,Ox$!,Oj$5!%tR:S>~O2S?0O2S?1!#Mn2?1!#_]>4qQ?0!%/?&~Q!,M9`>x!,r@3E!%B#/TP!}G%F!x_,p+01I!%/2%0f:!/#v2!#>D7!~6'GQ>s!%0:/p+01J!-:v+!#>j=!%b%0!#>X5?2!#>X+?2!#>X+?3!%16/!t@2O!%1\$=f0g01UjS?4fGQ5O!#=}B1Q3h!#=i7?!#d+$!#=R>!uZ'HQ>y!v'4K!v'>!uX$O3S?6!uH4K!uH7Q?4fHQ3jQ!tc1!$i\$!t`7J!t`7M!t`8!tR6M!tR;J!tR/!tD5K!tD7N!tD61!tD7N!tD61Q?4fK!tD,!$dl$!tD1M!tD7P!tD63!tD7P!tD64Q?4fN!tD-!s[3RO3Q1[g01W3!s?1S!|Q1p!/1I&Q!/1D$Q1]Q!/1:81XL!sp1T!/1=+Q1rg01Yg!sG1U!~w'4Q1{Q3RQ!-y^$3Rf0Q3jO3O1Q26Q1=Q?4fU!uB'S?7!yF$!#3&&!-s%$1?fVf2O2S?8!#]_%s!#7E+Uf!{t$9Q!#^8,!sN+0!#]<%?9!sm$Q?7f1O2g01[B!tC'f1f0O5O6f;f6O6i2w2H!-ps$w!s+$@!u125O!u1$!tp+;f1O2Q?9O!-TZ-@g01\OQ1oQ3RQ3E!s/&4z!s/'|!s/'~!s/'u!s/'v!s/'x!s/&55!s/'6!s/'7!s/'8!t1'Z!s/'^!s/'c!s/'e!s/'gQ1pQ3RO1O3!s$AS?:fTf:fL!tV$!'_G$Q?:O3S?;f2f!v&'1!x5$S?<Q26Q!#j''?;Q2!/$l$!v^'!#8R%j!si&=!#;L,E!si&>!s:,4z!s:&!&:{,4|!s:&!&Hu,4~!s:&!&;+/!s:&!&Hw,4v!s:&!&:p-x!s:&!&Hy,55!s:&!&HZ,56!s:&!&H[,57!s:&!&H\,58!s:&!&H]-Z!s:&!&v`/!s:&!&va/!s:&!&H`-e!s:&!&Ha-g!s:&M!#vM$?NO2S?OO2S?PO2S?QO2S?RO2S?SO2S?TO2S?UO2S?VO2S?WO2S?XO2S?YO2S?ZO2S?[O2S?\O2!#@E,w!#eP3w!&Dp']kS?]Q?>Q?\Q2wQ?>!#i$&EQ3R!-LV$p-0f0!-tQ$f1Q2wg01^GS?^!s>%2wQ2>Q2wi2x1pn0112x0003!#U~%!s#$S?_!sG$y1z!sG$y0003!#VD$x!s'$i2z;bv_unsignedi2{8bv_is_wfn10112!ss$2012z12{!z?$9S?`Q1BQ3jf0O6Q2wQ=_Q2wf0O2S?ai2|2H5pB212|Q2wei2}2H!#YL$}Q?\Q?]Q??Q?[!ui$?!ui&4z!ui<Q!ud'!ul+>!uo$w!ug9!sB5!u`'00S?b!sB'!u~4!uc>c!uc1?a!uS$}Q2w!///$|Q?[!uM$@Q?Z!sH$@!uM'|Q!vI3!sd&|!sd+}Q?Z!sd$AQ?Y!sH$A!sd'~!v3NwQ!xX$!uo9!v3?!v0Wd!v0EY!uJ$BQ?X!sH$B!uJ'u!uJQ!{P-wQ2>!{K;e!uq~!uq/!x:EX!un$CQ?W!sH$C!un'v!xx;!vT0W!sd$DQ?V!sH$D!sd'xQ!zD:!tJ0V!sd$EQ?U!sH$E!sd&55!tJHU!sd$FQ?T!sH$F!sd'6!wxQb!wQ~!wQQT!uG$GQ?S!sH$!$,$&57!v,HS!sd$HQ?R!sH$H!sd'8!wQHR!sd$IQ?Q!sH$I!#8%&Z!tJHQ!sd$JQ?P!sH$J!sd'^Q!}1:!tJ0P!sd$KQ?O!sH$K!sd'c!tJHO!sd$LQ?N!sH$L!sd'e!unHN!sd$M!xY%Q?!$01'g!tJG!s<&012|f!#|~&}!s0+!s:~!s:L4!s0&!#{?E!s3$wQ?=!#CD'ef0O!&;o$wf2f0f1O!&B/$UQ21Q?<O1e!#OM%!#GN'<Q!#Dg$O3eg01^lg01`;Q?:Q2VO3O6Q>tf:O1g01aQ!#L_$5!#Vw&!%nE,4f3O7!/F0-!%pD&!/F0+b!s?%!s4-!sG%1!-@>$_Q>tf2!#Hr-3!#Vh%HQ1;f!-BM$1!-y,%!/Ky+f2Q3o!t5&O!$+<$!/E}&>!#TS&jf3Q4{!sF%!/5f,2g!#Ur+fO4Q!/UF%1bnS?gQ?fQ>uO2O2S?h!#O%%!t#'?!t#,4Q3Y!t#$!sh,Q!sc%?!-p<$?iO!/[A,7Q5S!#]b&!s;+8!&7\-!s;'9!-Lw-!s;':Q!&9e+Q={f9!-E\%!#LE+Q!&96+Q>0f!-|$$3!%t^0!#Sf2>Q?3!&=`&!#Tr/4d!s=,O!#ap,!%r_,f=!%g,%G!%g,B>!%rX2!/+m=!s+Ji2~3spv!{_$~i301apB1130i314regs!s4$1i323Hl0!s3$2S?ji333Ha!s6%3S?k!se$6f0Q4aO1Q?kf0Q2XO1Q?j!/K1'f>p,1aQ1xf3O5!w4,>!#^I+!zX+!/Cx,Q1x!zZ<:!yY+Q1x!z['!yZ$!z+4;!sQ0!z,/!yr1B!yr7C!yr7D!yr7E!yr%!&0j$!s;'F!yf%>1!yZCIQ?3fC!yZ9C!yZB!%mc,C!y\:S?l!y_+If0O3S?m!yb_S?n!s/'o!s/%f0!#WB+Y!#ga'CQ!#j\$@O2f5Q3@Q!#O<%@!#O<%p!#9q&@!#9q:Ui341EpB0134Q21Q?pO1eS?qO2O6O1Q?of0Q!/3t^!/2ID|!/:RG{!/1a%3o!}j$2L!-U$+!/1dH!/1K$3!/8F$jQ2~!{b/!wB+12=Q!/0v11Q?nf0g01d6!#\y0^!#\y'g01eO!sC;O!&}p+fA!{j7B!{j7C!{j7D!{j7E!{jKHQ?3fB!{j9B!{jMB!#6HBH!#6H2S?r!{4's!s/'t!s/'u!s/'v!s/'w!{X29y!u`$>!#_k$>!$[;&0fH!v\%3nO2f8Q3n!{d'n!{d&x!{d'n!#C=:U!{_-xO1e!{\'w!|}/]!&3q$?yQ44!s<,~!&5x$44fjQ?yfH!-pH2!-p:/@Q3aO3S?z!s@$6!s+$7!s+$;!s+$!-o2,>5Q!-mZ0>3!s7%!-mO&S?{O2S?|O2S?}O2S?~O2S@0O2S@!#qA3@!#qA@5Q@0Q41Q?zQ?~!s8$6Q?}!s/$7Q?|!-m'%?{Q!-lx-!vW$!#qbSa!#qb,>:f9Q3!v;+a!wu%@2!wu'a!wuF@2!wu-v!wu/^!&8M$@3Q4G!$DT-1!-ck$Q4GfgQ@3fI!-mX2!-mJ/!sS$3S@4!s@$I!s+$J!s+$N!s+$O!wx0!-jj0>3!s7%!-j_$S@5O2S@6O2S@7O2S@8O2S@9O2S@!tv$!-D\3@!-D\@HQ@:Q41Q@4Q@9!s8$IQ@8!s/$JQ@7!s/$NQ@6!-j;%@5Q!-j00!x-X2:!x-/;f:Q2:!ud&2:!x-&<!x-&2:!#9c;!x--<!x--u!x-/_Q>3O2S@!$ae/=|!$JJ'@!+2T0A!&HB$@>fxQ@=fJ!|>$!'sk6>3O3S@!&z{/!s:&!'0u-U!s:&!'0v-W!s:&!'0w-a!s:&!#f~,2:!s:&D!y20!s:%E!y50!s:%!'0[-p!s:$!s7-r!s73t!s73v!s7&!#}8'S@GO2S@HO2S@IO2S@JO2S@KO2S@LO2S@MO2S@NO2S@O!z24O!z2?@?Q@N!s/$@Q@M!s/$AQ@L!s/$BQ@K!s/$CQ@J!s/$DQ@I!s/$EQ@HQ42Q@FQ@G!'rl%>3O2!#m02!zPX>3!#~<-?fE!t%$f;Q>3!w-,!zW%P!zW&>3!zWGP!zW-t!zW/`Q>!~$$Q!#:,/1!zW,R!zW0B!&Ky$@RfuQ@QfKQ>5!zW:5O3S@S!zW1!s:$T!zW1!s:$U!zW1!s:$V!zW1!s:$W!zW1!s:$X!zW1!s:$Y!zW15!yy0p!s73r!s73t!s73v!s7&!$+f,S@ZO2S@[O2S@\O2S@]O2S@^O2S@_O2S@`O2S@!+0;3@a!zQ@SQ@`!s/$TQ@_!s/$UQ@^!s/$VQ@]!s/$WQ@\!s/$XQ@[!zH$YQ@Z!zH'5!zH3!zFY5!zF1F!t#$f<Q>5!w1,!zF%b!zF'5Q!#f~V?eQ!#lF>@c!#bS~!#bSB!|P/b!|P-sf0feO1Q?r!#N\@6!#N\8i!#N\9jQ?lO3Q!#M|-!$7dIh!$7dF!-%dD!u<6KQ?6fE!u<9E!u<:!#H-5E!#H-BK!&FS<LQ?6fF!tQ41Q4i!s=,!tQ/!&FP8F!tQCL!&FPKp!%>L$!w9E!,xnC!u`1NQ?6!&q953Q4i!&p>8!&FP8I!u`CO!&FPHJ!snCP!&FPIp!%=&$!%/OD0!$?GH!&FS8L!t}CS!&FS0T!$?i$@d!$?i/n!#W-'XQ@dfJQ3@Q!#V8$Q4pQ!&D]+p+022f:fOQ4!#dm$[fO!$4%222O3!#R4%[fO!$3A222O3S@eO!&Df&@eO2O3p!'uX%!&DiCP!}K5!&2<&P!yB1!&Di9p+023!&Dl8!sA%!&Do7!sA&!&Dr6!sA&!&Du6!sA&!&Dx6!sA&!&D{6!sA&!&D~6!sA&!&E%6!sA&!&E+6!sA&!&E/6!sA&!&E26!sA&!&E56!sA&!&E8rQ!xJ=Q!xJ2!&E88p!%6#$!&@>924!&@>;24!&@>;24!&@>;24!&;{4g!sA,!%Y/15h!sA,!%S<15i!sA,!%N'15j!sA,!%IT2kQ!%ER05l!sR,!%IJ2m!sA,!%IJ2n!sA,!&EUQ!#5ZH6!#5ZF6!#==V>Q4ifS!yL=S!yL2!&Fd;26!yL=6!yL=6!yL=6!yL=6!yL=6!yL=6!yL=6!yL=6!yL7!sA+!%Oz2lQ!%Js05mQ!%Jf05nQ>P!&G>^T!#@_4!ws'T!ws2!&G>;27!&G>;27!&G>;27!&G>;27!&G>;27!ws5~!sA,!&7o20!sA,!ws261!sA,!ws262!sA,!ws263!sA,!%SP25!sA,!%M[27!sA,!%M[29!sA,!~K%!-YFep!%Mk$!~CE:!#DGPAQ4ifV!#DG4!yH'V!yH1!&IE<2:!&IE;2:!&IE;2:!&IE;2:!&IE;2:!&>94C!sA,!yH3D!sA,!yH3E!sA,!yH3F!sA,!yH3G!sA,!yH3H!sA,!yH3JQ!%S306LQ>R!&Iwc2;!&Iw;2;!&Iw;2;!&Iw;2;!&Iw;2;!w>5V!sA,!w>3W!sA,!w>3X!sA,!w>3Y!sA,!w>3Z!sA,!w>3[!sA,!w>3]!sA,!}`3_!sA,!}`&!-Urbp!%BC$!}^E>!}^C!&Kt<2>!&Kt;2>!&Kt;2>!&Kt;2>!&Kt;2>!xa5i!sA,!xa3j!sA,!xa3k!sA,!xa3l!sA,!xa3m!sA,!xa3n!sA,!xa3o!sA,!xa3qQ>S!&LN[2?!&LN;2?!&LN;2?!&LN;2?!&LN;2?!w@5z!sA,!w@3{!sA,!w@3!'}>'!w@5}!sA,!w@3~!sA,!w@270!sA,!w@271!sA,!%_[23!sA,!|{%!-RdZ>T!|`8!/|9C!&N$62B!&N$;2B!&N$;2B!&N$;2B!&N$;2!&a74!&N$&2B!&?N4=!sA,!x@2!&N$&2B!x@47?!sA,!x@27@!sA,!x@3A!sA,!x@3B!sA,!x@3C!sA,!x@&!&NZO2C!&NZ;2C!&NZ;2C!&NZ;2C!&NZ;2C!wB5K!sA,!wB3L!sA,!wB3M!sA,!wB3N!sA,!wB3O!sA,!wB3P!sA,!wB3Q!sA,!wB3R!sA,!wB&!-Op^p+02F!#:UF!0'9I!&PC&2E!&PC;2F!&PC;2F!&PC;2F!&PC;2!&b}4!&PC&2!&b}4!&PC&2F!xQ5\!sA,!xQ3]!sA,!xQ3^!sA,!xQ3_!sA,!xQ3`!sA,!xQ3a!sA,!xQ&!&PkM2G!&Pk;2G!&Pk;2G!&Pk;2G!v}5g!sA,!v}3h!sA,!v}3i!sA,!v}3j!sA,!v}3k!sA,!v}3l!sA,!v}3m!sA,!v}3n!sA,!v}&!-M_\p!%d<$!|NEJ!|NJ!%TX&I!&RJ;2J!&RJ;2J!&RJ;2!&dd4!&RJ&2!&dd4!&RJ&2!&dd4!&RJ&2J!x45w!sA,!x43x!sA,!x43y!sA,!x43z!sA,!x43{!sA,!x4&|!x4;!sZ+!#A+&K!&Rh;2K!&Rh;2K!&CN41!sA,!&@k22!sA,!&@k23!sA,!v`2!&Rh&2K!v`4!&Rh&2K!v`486!sA,!v`287!sA,!v`288!sA,!v`%!-K\[p+02N!{lGN!{lI!&T=&2M!&T=;2N!&T=;2!&ee4!&T=&2!&ee4!&T=&2!&ee4!&T=&2!&ee4!&T=&2N!wo5A!sA,!wo3B!sA,!wo3C!sA,!wo3D!sA,!wo&!&TQI2O!&TQ;2O!vC5!%i%'!vC5I!sA,!vC3J!sA,!vC3K!sA,!vC3!%iZ'!vC5M!sA,!vC3N!sA,!vC3O!sA,!vC&!-IgXp+02R!{2GR!{2J!#CR&Q!&Ut;2!&f=4!&Ut&2!&f=4!&Ut&2!&f=4!&Ut&2!&f=4!&Ut&2!&f=4!&Ut&2R!wR5X!sA,!wR3Y!sA,!wR3Z!sA,!wR&!&U~G2S!u~5]!sA,!u~3^!sA,!u~3_!sA,!u~3`!sA,!u~3a!sA,!u~3b!sA,!u~3c!sA,!u~3d!sA,!u~&eO!zPYV!zPGV!zPJ!#CD&!&iu4!&W?&2!&fY5j!sA,!w53l!sA,!w53n!sA,!w53p!sA,!w53r!sA,!w53t!sA,!w53v!sA,!w5&!&W?E2W!ua5{!sA,!ua3}!sA,!ua2!&W?&2W!ua4!&W?&2W!ua4!&W?&2W!ua4!&W?&2W!ua4!&W?&2W!ua'!&W?X2Z!ynG!/v&I!&W?&2!&ij4!&W?&2!&fa4!&W?&2!&fa4!&W?&2!&fa4!&W?&2!&fa4!&W?&2!&fa4!&W?&2Z!vp5I!sA,!vp&!&W?C2[!uD5N!sA,!uD3P!sA,!uD3R!sA,!uD3T!sA,!uD3V!sA,!uD3X!sA,!uD&!&W?U2^!y4G^!y4J!#83&!&iK4!&W?&2!&fU4!&W?&2!&fU4!&W?&2!&fU4!&W?&2!&fU4!&W?&2!&fU4!&W?&2!/_f'!&W?B2_!u#5l!sA,!u#3n!sA,!u#3p!sA,!u#3r!sA,!u#3t!sA,!u#&v!xRTb!xRGb!xRJ!#OL&!&hp4!&W?&2!&f55{!sA,!v63}!sA,!v62!&W?&2!&f54!&W?&2!&f5'!&W?@2c!tb4!&W?&2c!tb4!&W?&2c!tb5;!sA,!tb3=!sA,!tb&!&W?Rf!wpGf!wpI!&W?'!&fr4!&W?'!&dT4!&W?'!&dT4!&W?'!&dT4!&W?'!&dT'!&W??g!tE4!&W?'g!tE4!&W?'g!tE4!&W?'g!tE+!&W?Pj!w6Gj!w6J!#LC&!&dt4!&W<'!&bs4!&W<'!&bs4!&W<'!&bs'!&W<=k!t$5^!sA,!t$3`!sA,!t$&!&W3Nn!vTGn!vTJ!#K`&!&bv4!&W3'!&a:4!&W3'!&a:+!&W3:o!sc4!&W0'o!sc+!&W,K32!urF32!urJ!#;@%3!&`x4!&W,&3!&_Y+!&W,733!sF+!&W&I3!$>NF36!u8J!#<Y%3!&^w+!&W&I3!&]hF3!&]h>!&W&A38!t/3!&W&538!-;J9U!&W&637!sy2S@f!sE'!-;E/U!sG,g!tB&!&W&+37fqO2S@h!-;,,U!&W&$@iO2S@j!&W&'!t,,!#3^%!yD%!t+,kQ@gp+02e!sW'k!#P`0>2!sW2l!sW&R!sW'l!sW/5Q>y!sW2m!sW&1!sW'm!sW-1[Q?6!ug2n!sW%1W!sW'n!sW/!-<c&!sW+Q@g!&X4+!&X8,@!,cV&!&X8C!sr$!&X83@oO2O2S@p!&X81@o!&X8F1V!&X8K@p!&X8'!x9%p+01RO!&X87@hQ@iQ!&X8?3:!&X8H3<f!&X8Z3<!&X8H3>f!&X8G3>!&X8;3=!&X8,3;!&X8V3>!&X8H3@f!&X8G!,yY$!&A#+@!-Cj0c!&W^$@rQ!s?12=!s?&s!s?3^!s?&t!s?231!s?&u!s?3?!s?&v!s?$!y\%vO2Q@up+02h!&Xj,@tp!#|W$!&Xj'@sp!$eQ$!,|36!,{}4!-%K$!-%=->!,z32>3!s7%!-#<-S@wO2S@xO2S@yO2S@z!$mj3z!$mj>;AQ@y!s/$YQ@x!&Y_%@w!,yEc!$m6+@rp!'@B$UQ!$r5'!$m2${!y;1!$m27!$lP+!$ksm{!$ks%Q;=Q!&[RY3@!&[RH3Bf!&[RG3B!&[R0@|!{S0e!&Zx$@}Q!s?12?!s?&~!s?3`!s?%A0!s?233!s?&1!s?3A!s?&2!s?$!{S$A2O2QA1p!#FY$!&\+'A0p!#}I$!&\+'@~p!'&r$!,mu6!,mg4!,sF$!,s8->!,ku2>!tv$3Q!,q7+SA3O2SA4O2SA5O2SA6O2SA7!{V3A7!{V@mQA6Q!&\y$A5!s8$nQA4!&\y%A3!,k/e!{a-}!#<i$3W!{a'W!{a%A8!yI,!$}5DA8!zn+iQ!&]yY3B!&]yH3D!#:L/!&]yN3D!&]yH3F!t10!&]yN3F!&]yH3H!#<b1!&]yL3H!&]yH3J!t10!&]yN3J!&]yH3L!t10!&]yN3L!&]yH3N!t10!&]yN3N!&]yH3P!t10!&]yN3P!&]yH3R!t10!&]yN3R!&]yH3T!t10!&]yN3T!&]yH3V!t10!&]yN3V!&]yH3X!t10!&]yN3X!&]yH3Z!t10!&]y8!,FM0UfRO!#Fp&Z!&]z$f0n!%kk&!&K[$!&Z-9!sFC1!sF31!sF~!sF~!sF~!sF~!sFo!s+$XQ@he!#Nu$!&ZN+352K!yw$3!#=-$!&ZN~!&ZN~!&ZN~!&ZN~!&ZN~!&ZN~!&ZN0362M!y\%6!u`Ci372r!sR%7!s~7!&Xt/383W2'pB2138i392K!zc$39i3:2V!s2%:!t?+!+~N:3;2M!sR%;!tkE<2r!sR%<!tkE=2UB!tj$=!s+ei3>4HCK4!s4$>i3?2G!s2%?i3@4Hfm!u|%@i3A4HMr!s4%Ai3B4HMi!s4%!tZ$2Ni3C3E!&^P$3C!uM$r!z<H!&^|C!s+$!&^v&3D3T!,1]$3D!wHEE3T!,1]$3E!wIEF3T!,1]$3F!z7EG4HC!,5F$3G!{3H!&`Oj3H3Hge!tG$H!#<,/1!#6}-i3I1o!wd$I!s^$k!t+$li3J3T1!v0%J!t9+!v]<K3T1!v0%K!v0EL3T!,17$3L!sSEM3T1!v\%M!sSEN3T1!yn%N!w1Hn!w1H!,0GC!sL$S!w&+12L!w&%!1n&0!s+$pi3O3S11!w8$Oi3P3S1!sl$3Pi3Q2K!vc%Qi3R2S!wD%R!z{ES2M!s^%S!zzET2r!sR%T!yWEU2E!#3E$Ui3V3Hfm!s3$V!sE$2i3W3HMi!s9$Wi3X1M!s1$X!t7$3i3Y3R!y%&Yi3Z3R!xa&Zi3[2R!uQ%[i3\2R!sK%\!s+$1o").
Qed.
End RUNZ.

Theorem u0_adler32_z : U0_adler32_z_stmt.
Proof.
  unfold U0_adler32_z_stmt.
  intros regs m rom retw usp a adr len R1 Hret R2 R10 R11 R12 Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd.
  change (2 ^ 64) with two64 in Ha, Hnw, Husp.
  exact (uadler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd regs R1 R2 R10 R11 R12).
Qed.

(** NULL arm ([len = 0]): prologue, halves, [bne a2(=0),a0(=1)] taken,
    [beqz a1] taken to the epilogue with a0 = 1 *)
Theorem u0_adler32_z_null : U0_adler32_z_null_stmt.
Proof.
  unfold U0_adler32_z_null_stmt.
  intros regs m rom retw usp R1 Hret R2 R11 R12 Husp Hstk.
  change (2 ^ 64) with two64 in Husp.
  set (M := am13 m usp regs).
  destruct (upro_run regs m rom usp R2 Husp Hstk) as (r1 & M1 & S2 & K1). fold M in M1.
  assert (S11 : getr r1 11 = Z_to_bv 64 0) by (kb_chain; exact R11).
  assert (S12 : getr r1 12 = Z_to_bv 64 0) by (kb_chain; exact R12).
  assert (PRE : exists r, msteps USEGS (mkst r1 ((waddr! (AddrU.f_adler32_z + 0x38)) : word) M rom) (mkst r ((waddr! (AddrU.f_adler32_z + 0x4f0)) : word) M rom)
           /\ getr r 10 = Z_to_bv 64 1 /\ getr r 2 = Z_to_bv 64 (usp - 128) /\ lkeeps ULH r1 r).
  { eexists. split.
    - stepi F_adler32_z_x38 D_adler32_z_x38.
      stepi F_adler32_z_x3c D_adler32_z_x3c.
      stepz F_adler32_z_x40 D_adler32_z_x40.
      stepi F_adler32_z_x44 D_adler32_z_x44.
      stepb_tk F_adler32_z_x48 D_adler32_z_x48 ltac:(condZ).
      stepb_tk F_adler32_z_xa0 D_adler32_z_xa0 ltac:(condZ).
      apply mst_refl.
    - repeat split; gres; rwR; first [reflexivity | assumption | solve_lkeeps]. }
  destruct PRE as (r2 & M2 & T10 & T2 & K2).
  destruct (uepi_run r2 M rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
              (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
              (getr regs 26) (getr regs 27) R1 Hret T2 Husp)
    as (r3 & M3 & W10 & W2 & W1 & W8' & W9 & W18 & W19 & W20 & W21 & W22 & W23 & W24 & W25 & W26 & W27 & K3).
  1-13: subst M; slots13.
  exists r3, M. split; [|split; [|split]].
  - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
  - rewrite W10. exact T10.
  - intros rr Hin. cbv [callee_saved In] in Hin.
    repeat (destruct Hin as [<- | Hin]);
      first [ rewrite W2; symmetry; exact R2
            | assumption
            | kb_chain; first [ reflexivity | assumption ]
            | destruct Hin ].
  - subst M. apply am13_frame. exact Husp.
Qed.

(** the wrapper: [slli a2,a2,32; srli a2,a2,32; j adler32_z] *)
Theorem u0_adler32 : U0_adler32_stmt.
Proof.
  unfold U0_adler32_stmt.
  intros regs m rom retw usp a adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Ha Hadr Hnw Husp Hstk Hbelow Himg Hrd.
  pose proof (mod32_range v) as Hl. change (2 ^ 32) with two32 in Hvl. rewrite Hvl in Hl.
  assert (PRE : exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32) : word) m rom) (mkst r ((waddr! AddrU.f_adler32_z) : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 10 = Z_to_bv 64 a
               /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len /\ keeps_cs regs r)).
  { eexists. split.
    - stepz F_adler32_x0 D_adler32_x0. stepz F_adler32_x4 D_adler32_x4. rewrite Hvl.
      stepz F_adler32_x8 D_adler32_x8.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity. apply (proj2 (keeps_cs_lkeeps _ _)). solve_lkeeps. }
  destruct PRE as (r1 & M1 & S1 & S2 & S10 & S11 & S12 & K1).
  destruct (u0_adler32_z r1 m rom retw usp a adr len S1 Hret S2 S10 S11 S12 Ha Hadr ltac:(lia) Hnw Husp Hstk Hbelow Himg Hrd)
    as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split; [| exact F2].
  eapply keeps_cs_trans; [exact K1 | exact K2].
Qed.

Theorem u0_adler32_null : U0_adler32_null_stmt.
Proof.
  unfold U0_adler32_null_stmt.
  intros regs m rom retw usp R1 Hret R2 R11 R12 Husp Hstk.
  assert (PRE : exists r, msteps USEGS (mkst regs ((waddr! AddrU.f_adler32) : word) m rom) (mkst r ((waddr! AddrU.f_adler32_z) : word) m rom)
           /\ (getr r 1 = retw /\ getr r 2 = Z_to_bv 64 usp /\ getr r 11 = Z_to_bv 64 0 /\ getr r 12 = Z_to_bv 64 0
               /\ keeps_cs regs r)).
  { eexists. split.
    - stepi F_adler32_x0 D_adler32_x0. stepi F_adler32_x4 D_adler32_x4.
      stepz F_adler32_x8 D_adler32_x8.
      apply mst_refl.
    - repeat split; gres; rwR; try reflexivity;
        first [ apply (proj2 (keeps_cs_lkeeps _ _)); solve_lkeeps | apply bv_eq; vm_compute; reflexivity ]. }
  destruct PRE as (r1 & M1 & S1 & S2 & S11 & S12 & K1).
  destruct (u0_adler32_z_null r1 m rom retw usp S1 Hret S2 S11 S12 Husp Hstk) as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split.
  - eapply keeps_cs_trans; [exact K1 | exact K2].
  - exact F2.
Qed.
End FXG.
