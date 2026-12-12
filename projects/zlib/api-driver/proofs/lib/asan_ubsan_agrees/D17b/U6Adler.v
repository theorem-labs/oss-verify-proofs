(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
(*                (         ,              ): an unused Require Import of an old-image module was dropped here *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SumWalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzZ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzCk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6Adler_code. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzAdlerLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6AdlerB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_U6Adler () := KReplay.lz_vm "##}IC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWf!sIA7Z_to_bvC9!ucZ4D17b7U6Adler4am13!vp29Datatypes6option00!t;i8am13_img!sua;!su&Base6img_ok!xh\7FuzzMem>readable_growsC:!svZ5WorldMTgt_checksum_fuzzer_dsl!sQ%1M?loaded_segments!v}i:!v}$!u6$I!z^?!|P93and00C56Stdlib6ZArith6BinInt1Z2le!{[@1!s`>t!}i:x!tY4!z9,4list!~1g3rdn!tj<3addK!tQ;3nat!~'4!sE21K!|JC!sH=!uY%2!sFB1!y3oframe!vr\5Frame9!sk$_mod!x'=prod00K!sFA!yI=3sub!sC<6eq_dec!tK26Specif7sumbool00C!{K8not!#32c8bytes_at!tq=to_nat!tQ88eq_ind_r!{{9or!vV4!#;$+1!#5>d!u2'!xy&!u8<of_natK!#30;1!y\b6in_rng!u{8!#;q$0!#;N@;bv_unsignedC4!u=&9micromega;ZifyClasses7rew_iff!z-=max!sjB9and_morph!sOB6eq!t:$!sLA5mkrel!y79iff_refl!siEappI!#4M?0!sj68ZifyInst@!xR%_!zk%_eq!v><8max_specI!su5:ZM!tl,!s]$!x{$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!sR66VarMap1t03!sD@2!sD@1I!sD?!v@75Tauto8GFormula08I!ugC7!sQ'!xZ7!su%5eKin!#7T=uni!t\?4kind!vD8!t|36!sJF5!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op2!tg8!sp2!#=B=!vb$!t8J!viG3!#??C2!t;I3!uME!sIF4!u%F7!z?<8B!sJ&!sH6!}L-CZ!sT$Checker_sou!zt?!#=}$K!sFA1!t@A=!t@0!sR6!}d&4f!|O5!#7T$5False!#F#^AgentLib7u64_li!#?<<>pow_pos_nonneg!#:l<pow!sC<:pow!sg&!vy<:comparison!#J0=7!sL%e!ySE7!#>ja7outside!#Q<iupro_runI!td[6CatSim6msteps!#Vvgmks!#EoaLib6lkeep!#P\i3UPK!sp\3cks7CkModel?a!su$2_z_model!u]\<RefMemcpyLib8!ua$_cs!#Az77and_indK!#H2:2!s@<!#38+5Lists4List2In!t686!#IC$!w8a8!w8&A7ua1_run!#8#C!#@s%4!}1>3Pol!#]>A3!#Jlc7byte_at!uvj3ULHC;!z{hFXG4RUNZ8uepi_any!{{jaM2!|mkKE!#ON9x!#Ms]!#4I%<!#4I$_trans!}#i<callee_saved!{s<sym!sB89False!|:n;uhalves_run!#4Ug4lo16!spihi16!#;};;lt_ge_cases!t=iNMAX!vtiB9ubody!vr`!sw13UKP!sqj:ulong_hea!yZk4CK!xa^!tl17NEG5552!suj4ULH!#a0i8ust2!xA$!#@5c6regupd!tfi7aM2!#l{d!st'9aM2!#l&%!svm!#d]`!vU+:getr_other!zxj9CK16_kep!#bB86or_!#Kw/!#vp<0!#ELc=incl_regs_dec!uWj3CKR!#3>pbody!zwns!#3@b!st'6!st$8".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
#[local] Abbreviation W8 v := (word_to_le_bytes 8 v).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma am13_grows : forall m usp regs, mem_grows m (am13 m usp regs).
Proof. intros. unfold am13. grows. Qed.

Lemma aM2_grows : forall m usp regs, mem_grows m (aM2 m usp regs).
Proof. intros. unfold aM2, am13. grows. Qed.

End FXG.
Ltac fm1 := eapply frame_mod_trans_same;
    [| eapply frame_mod_weaken; [| apply frame_mod_wbytes; rewrite lenW8; change (Z.of_nat 8) with 8%Z; u_norm; lia];
       intros a [Ha _]; split; [|exact I]; rewrite lenW8; change (Z.of_nat 8) with 8%Z;
       intros Hin; apply Ha; unfold in_rng in *; revert Hin; u_norm; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

  (* [comment removed for export] *)
  Definition UPK : list reg := [1; 3; 4; 8; 9; 10; 11; 12; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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

  (* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End FXG.
Ltac kb_chain :=
  repeat match goal with
    | K : lkeeps _ ?a ?b |- getr ?b ?r = _ => rewrite (K r) by (cbv; tauto)
    end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac slots13 := unfold aM2, am13; rdn_solve.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section RUNZ.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 128 <= usp < two64.
  Hypothesis Hstk : store_ok USEGS m (Z_to_bv 64 (usp - 128)) 128 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 128 \/ usp <= adr.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

  (* [comment removed for export] *)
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
    (*             (   ): the case split first, then the 13 slot reads per case in two sentences (one 2.84 s sentence
       before) *)
    destruct HM as [-> | ->].
    - apply (uepi_run r2 _ rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
             (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
             (getr regs 26) (getr regs 27) R1 Hret T2 Husp).
      1-7: slots13.
      all: slots13.
    - apply (uepi_run r2 _ rom retw usp (getr regs 1) (getr regs 8) (getr regs 9) (getr regs 18) (getr regs 19)
             (getr regs 20) (getr regs 21) (getr regs 22) (getr regs 23) (getr regs 24) (getr regs 25)
             (getr regs 26) (getr regs 27) R1 Hret T2 Husp).
      1-7: slots13.
      all: slots13.
  Qed.

  (* [comment removed for export] *)
  Theorem uadler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps USEGS (mkst regs ((waddr! AddrU.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at USEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 128), 128%Z)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_U6Adler ()) [] "#2z`p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q1<g003fS1?f0g004mS1@Q!t5$5PS1A!sx$g005nS1Bg006JS1CQ15Q!sA&O2dO3S1DO2S1Ep,4retwO3Q!t#$Q1?f1Q!su$!sU$!tm,FQ1BQ!sn&F!si&GO2g006mS1HQ1;p,3uspO2S1I!su/2!su1!v1$JO1S1K!sx-K!sx&LO2Q!ss&1aO2S1M!sq/3!sq-1!sq&NO1S1O!sq-O!sq&P!sq,3adrO2S1Q!ss/4!tf12!sy$!uc&RO1S1SO1S1T!t$-T!t$&U!t$-lenO2S1VO3g007SS1Wp,1m!v%%f5O3!ws%8^S1XQ!xp&8!t2%YO1pB1000S1Zg009@!s_-6p,4Huspp,4Hstkp,4HimgO6g00:OS1[f0!xP$;`S1\g00=0S1]p,1mf1!uc%!tg%g00>_!s|-7O3p,3HrdO7g00@0S1^g00@NS1_g00@iS1`g00AES1af0O2S1bg00AcS1cf0!ua'!x`$B?S1dQ1Y!s%$>Q1Xg00BYS1eQ1YO1S1fO1S1gg00C9S1hQ1]f4!vO%g00D?S1i!tt%f2O2O2S1jg00D\S1kg00E;S1lO1O4g00EZQ1fg00F<S1mQ1Y!{T$F\S1n!t6$O3O2S1oO3i201bpB0120O2!vr%i211ipB1121S1pg00G<!v#-8!v}&!t4$HMS1q!v[$2Q1mg00IV!y8$^O2S1rg00J6!s6%!u9+JVS1s!sq%!yT'!}b$tO1S1uO2S1vO2S1wQ1uO4Q1nQ1rO1O3S1xO3S1yQ1ZQ!t@&0Q!s:%zg00K3S1{!w,%Q1a!w-$KSS1|!w$$^!s?,3S1}g00L3S1~Q1}O1S20O2Q1|Q1}Q20!sU$eQ1^!y8$LLS21Q1]f3!w9%g00MVS22!x=&1O4Q!sF$!v;&adrQ!sC/S23O3f0Q!t@$N6S24!u~$a!s+$bQ1cQ!x:+1O2S2!|\/!s%~!s%mtO1!s$'S26!s3,!s$~!s$$S27O2Q1`!#7:&f!|g%NTS28!s=$!vu'3O2Q1v!sR$!z0%!#4|'29!{S'!wT$_!wW%f0f4O2O2Q!}W0gQ!}=$p,1mQ1jQ1kQ!|s%Q1oO3!|H'S2:!sv%!|F%!#6$+C!#6$&TQ1BO3S2;!#5W&!t:$3!tN26!tN<fA!tL=!tI4!{&%!z]%f;!z[+f6!zt:!s?%O3i223HMr!sp$2i233R12!s3$3i243Hrd!s3$4i256Hbelow!s6$5i263Hn!s3%6i274Hlen!s4$7i283!s3$01!wd&a!}X$!{f/!s7$S2<Q!xG2!sO%!s]%2<!x9%!x$;!sR$O2S2=Q!wQ;BQ!wC,!sU%!wD$2=!w69@!w6Ig00NnS2!w;2!v|0Q1a!v}$2!sf$!s+%!sr%4!s+$5!s+$6!s+$7!#3G$f0p,!vd%,!vx$,!w6',3Hrdf9f6O<i291e!s[$9f0O1Q20g00OH!tL&f4Q1x!#4?,!{z'!vU1g00PXS2?!#4h-1S2@!#:K%Q8S2AQ1~g00QS!vX&25O2S2BQ!#7J$3O1S2Cg00RYS2DQ!#5;%v!s+$~!t7$`!t4$S5S2E!w?$jO2S2F!xp%2FQ1if0Q1uO2!s$$1i2:1z!uK$:!ss&25!ss/Q1vf0!sc$f0Q1i!t9$uO2S2G!sf%!sa%g00S_!sW'a!#6^$HQ1cf1Q2@O2S2IO2Q1_Q!s;&g00TFS2JQ1a!#?}'2K!yf%Lg00TcQ2HQ2I!sV'Q1^f0i2;1x!t=$;!tu$JQ!#>9$!s9%S2M!vo'S2NO1S2O!vp$UL!sq$HQ2>p-0Q2HO2Q1!s1&Q2HO3eO3g00V2!uk$^!|5$^f0!t6'c!s=%g00VW!tY$f0!vT%<1y!sJ$<!sP%f1f1Q2>Q1^f1O2Q2@Q2Og00W5S2Pg00WZS2Q!t0'^Q2?Q2?!t60!s1,2Q!sn%Q2?f0O1!uV'!yG-Q2NQ2P!sI$!sz'22!si0?Q2Mg00X9!sY%!#<~%2!#=2+O2O<!s$$6f0O4S2RQ!w>$Xf!wX0S!~j$_!u|$!s=+!#=y$Q2K!s7&3!xH%1`!#>M,S2T!sM+Q1aO3!xI%U!s5$^p,2Ha!yC+!#Gc%2VQ1cp,1aQ27O2S2WO2S2X!yJ$VQ2W!zN/!#9g+6O2S2Y!{A&YQ!zR'f0!s[%p-0!w:,!s%&mg00YHS2Zg00Z4S2[g00Z`S2\!xT%[IS2]!sO$k!s%4l!}b%^O1S2_O1S2`O1S2aO1S2bO2S2cQ!sl$Q!sg%2!uL$d!s4'`O2S2eO3!z+$\2S2fO2S2gQ1mQ2ZQ!s/6[!st'!s}+e!t-1_O2S2hQ!t},lO!}-$iO3O3O3Q2fO2!ss4d!s/'!s_+lO2S2jO3S2k!s[+nQ2ZO1!sn%!sr$1e!s8$g00\^S2l!sh$l!vP%]<S2mQ1^f4O2f2g00]ZS2nQ1^O1O4f1!sN%Q!sI%5O2f3Q!sD+O4S2og00^8S2p!#D4&^VS2qg00_:S2r!s;'_eS2sg00`DS2tQ2tg00`dS2ug00aDS2vQ!sQ&Q2sQ!sG$Q!sB%hS2w!sB:bLS2x!sB:c0S2y!uU%c[S2z!vG$!x>${g00d>S2|g00deS2}!sA$!zp$~O4g00eHS30O7Q!t&9Q!s}$Q!s]&4O2S31g00ehS32Q2~O4Q30O7O7Q!u,<fO!s?7f7O6!tAA31Q32Q2{!t1+S33O7g00g3S34Q2tO1Q2q!sg9!tZ8!uXB{g00gUS35!uc'!#Qg%2S36!tR&S3!vEB36Q2|Q31!v5,!txCq!txV!xL%!#Vm&S38Q35!wR,!tA,v!t&Tg00h<S39!xa-2!t5+:Q2~O3Q35g00h_S3;!sL-3O2S3<!ti'uO2S3=O3S3>!tc'!vUA<Q35Q3:!vU+O8!vWD!x:A!v08g00iB!yGl3>!u'$!vJ$3:Q36O3S3?!ufI?!y=$9!sm'=O3!uq,6O8!s$%g00if!sl,!vs$@g00jHf0f2Q2>g00k:S3Ag00kZS3BO2S3CQ1>Q!s9$l:f0f2O2Q3BO3dg00lf!wc$af1O3O4S3Di2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#Aw$@i2A4__x!#>'$Ai2B4__x!#F2$Bi2C4__x!#F:$Ci2D4__x!#FB$Di2E4__p!sl%E!#;75!#=X,!#N^$>Q1^f4f3!#=O%f5!s9'!#=?%S3E!#=h&!sZ+cf3f5!#M@$!#Ol+5!#JJ'1if4f6O2S3FQ1sf3!#E5%Q1`f3!#OH$!#J`&!sy$6!t-,sf4!{F&GQ1if5!sl%H!#=h$3HQ1iQ3G!#F+'g00mES3I!#J,'!s+;12@!s+$A!s+$B!s+$C!s+$D!s+$Ef0Q2Tf6!#Ir%:!#\w'uspf7f8!#Iu,4HlenO:i2F7__arith!x,$Fi2G2H!#BO$Gi2H1H!s1$H!#DO$n201100001012!s/$00i2I2a0!sc$Ii2J3z13!s3$Ji2K3H!s3&Ki2L3Hi!sM%LQ!#I8$2B!uq%bS3JQ25Q2RQ2LQ2SQ!#B/&g00nlQ1F!wa$:O1S3KO2S3L!xe%Q1FO2S3M!#Os%3K!v|%1ag00oTQ1F!s9$S3N!wm'S3O!s/'P!#PP&!si$QQ2Dg0101!s[%f1O3pB!uR%M2Ha!ux$MS3RQ!sP$!t>'N!#N~/MS3S!#D/$!#Cd/!z,&!#Ca+8O2S3T!xw&T!sl$O2!#C_&f6!}f$10Ug011;!tp'O2Q3MeO1S3UQ3O!#D+7!#AD0!#Cp,2bO1S3VO1S3WO2!sG'iQ2j!#B''S3X!sh<3W!#7|$Y!s?03VO2S3Z!#BR,!#CG-^O2!t,&!t1-[!t1&!t:+!s8,!sA5!t^4!tN+!tC,!#Dm-!t;1!sc@k!sM33X!#DF4O!#DP3Q2oQ!#CR%!#9b;v!#9'k2{Q2|Q!#?7'!#A8F!sS+O7Q33!#?9Ew!#;wZ!#<o'!teB:!#@s~!#@s%!#@c$!vG,!#@c]!#<W&<!#=:%\!t$$!#@L$~!#<k-!vBB~!s^$<!#@3N!#?=V=!#@J0!tbC2|!#BT%27O2S3]!w\M!tT@\!xR$]!wE4!sr93!t<b8!vy0S3^!su,!{4]!xd+:O3S3_!{BI_Q2|g011!#40$!#FM$FO2Q1;O3S3`!xk-!s$/Q3@Q3D!#A~$!#Ar$!#Ai$!#Aa$!#AY$!#AQ$!#AI$!#AA$!#A9G2!#A9,2O3O2Q!#@}0!sF$cf2!#@}44!#@}-3f5O2Q1sf6!#@z,6f3!#@z-!sy%u!#@}$cf6!yi$!#:o%F!#eQ+af!#j|1!#AU,aQ1if7!#;R$!#fB%3!#<@$!#<B,!s+G!#AGI9!#k}'lenf=!#<y%:f;!#AG/!sH%Hn!#AT&p,4HadrO=!#AP&N7__sat15!s7$N!#A[$!#AV70!#AV+!#AP&O!sc&4!s7$O!si'212J!#AY$!#AR$O2O6!#AV%1wO2Q3JQ1v!#AQ4Q3LQ3PQ3RQ!#?]@vO2S3!#s'$v!#?S1Q3UQ3O!yb$!#;F$!#;2+m!#`~%S3c!#;<C!#4k[!~#+!sSB<!#3j/O7S3d!~Vg!#Q&&S3e!tOB>!tO$!~3/!~#A!vq$!|4'!#h2'!|4%S3f!wd-sf1!#JE%gO2S3h!{o$g!{o312@f0!{$'!#{z$2S3i!zT%!zID1!zI3!z>GCeQ1BO4g012?Q2BQ1xO2ei2P2Hi!t3$P!s+$1O8i2Q2H!#k-$Qf0O1i2R1si2S1nn200112R0002111291112S!t3$Ri2T2Hf!s\$Ti2U2M'!s2$UQ1ZQ1z!#t$41!#{]5Q23O3!vB-Ug013Fp,2fxf:!#pE%ro!$#T2!$'S%O8Q1dQ1=!s%$_g014US3jQ1]g015^S3k!sn%;Q1@!}@$!#|?41!s+1!s//RO1S3lO1S3m!#y_%3!#ou$3o!#yy33p!$-Z&;Q3pO2dO3Q1<e!u6,O5Q!t\'0!t\7!tJ-!t,7q!t,-q!t,+S3rQ!$/K/;O3!t='O3!z_$!#uC&0Q1GO2S3sQ1wO3g016eS3tg017mS3uf;f0!#i|$i2V1r!x4$VO2!v{/Q!vv$!u;+<!u;&!uo$O3S3v!ub@!u7$O3S3w!u#1<!u#?!#{o$F!s`&xO2S3y!u5$S3zQ3tQ3uf<!u-'!u%%!u#-d!zC$Z!u05>Q!tz1S3{!sB+1!$7%%!}^$!sD&|!tg2!$79'K!tg&}O2S3~!$-P&197S40!#m@$!#mn$41O3S42!z_%:LS43f>f1O2Q1z!#V6$i2W2m!|I%W!u@'O2f0!w?1!tt,0Q!ve3>!ve3!v?+>!v?'!v#5?Q!w{:1!t-4?!wm<1Q!w_$44!w_$!tC&?f1!#Z]$!wTEB!tS4!w6&!vO$Q43fB!vJ0!vD6!sw1A!uL;3!uL4A!uL<4!uL&5!uL/Bf4!#sT'!sO'5!sO&6!sO/C!$9c$!usEF!usDF!usC!tX+7!tX$!tU/Ff8O3Q24!sG&GQ3}O2!s3$>Q1<f0Q1M!$$Q&fDQ1?f9!sH$S47f0Q3}g01;[S48!#?L%28!s^$6Q15O1S49!$=H,3O1!{q%4:Q3}O3S4;!sU&!sM0!$=i&!sR&<!sR&=!sR77!sM+>!sM&?!sM78O1S4@!sP&A!sP&B!tK:7O1S4CO1S4D!sX&E!sX&F!sX,3}!s:&G!sl4O!s\&H!sH$!sE,2;!s72!$@Z-4CO1O1S4I!sc&J!sR<1!sR+!#3_%4L!s~>1J!sR%M!sR&N!s~>1JO1S4OO1S4P!sU&Q!t%?N!t%%R!sR&S!t%?!sR&!$4<%4U!s~?S!sR%V!sR&W!s~?!sR&X!sR&Y!s~>3!#{?$4Z!sR&[!sR;3mO1S4\!sM&]!sM%3I!|j%!s$5S4^O2S4_O2S4`O2S4aO2S4bO2S4cO2S4d!|$&4!#N4$u!$HB'4eQ1c!$?z%27O2S4fQ4dQ4eQ4fg01<8S4gQ4;Q4cQ4gQ4=Q4b!s/$?Q4a!s/$BQ4`!s/$FQ4_g01<RS4hQ4GQ4^Q2!ze&O2!#]v-i2X2H!~v%Xi2Y2H!#k8$Y!#E?&!#kU$!#E0%p,2HaO5g01<lS4i!{]'uO3eO2O6Q!#3Z'9Q!$I{$M!#3N-HQ4H!#3N1Q!#3N&S4j!#3Q$:!sK$f1Q4HQ!#3I149Q4!sE$3S4k!s:-<!s:&l!s:->!s:&m!s:-A!s:&n!s:-E!s:&o!s:,3}!s:&p!sN-H!s:&q!s:,2;!s:&r!sN-J!s:$!s7-L!s73N!s73Q!s73S!s73U!s73W!s73Y!s73[!s73]!s7%!zs,S4s!zt3tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{!zy,!zT$Q4{!s/'gQ4kQ4z!s/$lQ4y!s/$mQ4x!s/$nQ4w!s/$oQ4v!s/$pQ4uQ4hQ4qQ4t!z\&4HO2S4|!#eY0!z[%!zUEQ!zP%4H!zP7:Q!$PZ$Q!zP/I!$<w%!zP-V!zP,}!zP%;!sK$f2!x_$!zP72;O3S4~!s:-<!s:%50!s:->!s:&1!s:-A!s:&2!s:-E!s:&!x'-3}!s:&4!sN-H!s:&5!s:,2;!s:&6!sN-J!s:$!s7-L!s73N!s73Q!s73S!s73U!s73W!s73Y!s73[!s73]!s7%!zP-57!zN058O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@!zS35@!zS-~Q5?Q4gQ50Q5>!s/$1Q5=!s/$2Q5<!s/$3Q5;!s/$4Q5:!s/$5Q59Q4hQ56Q58!z\&2!tP$A!z\1!z^T2;!z^7;Q!$W8$VO3Q!$PP+!$'C&Q!$PP2!s?&3S5BQ1~Q5BO1S5C!sO%5BQ5C!#DtFN!#DtCN!#DtB5Bg01=CS5D!tk-^!uM,@!vS&E!$K1%0O2!vO&8f3!u='f0!v$/?Q!$GD-!$-='5FO3g01=_!u2%H!#U4'!$Xx'fF!#^G5!$IS+!$=>'27O2S5G!#^E'!#d~%!#^B2!$7E,2O2f1!$7E+!#^QC!#gaC!#]e+S5H!#]c'5H!#gIH!u$'cQ1if0!$B6$7O!$L8%f1f2!s7&!#dT4!$[I&!v0+HnwO3!#\7&!#\1LS5I!w26!$@D$!$R8%5J!w#0!v|2!#b6D!#lK-!#`\E!#p~'!#`&F!#hb+0O2Q2H!#_P3!v;$!#f{$2!v<D!#fj3S5Kf@p,1af6f5f0!vH$!vM9!tT%!zX'!vO0!#za/g01>n!s-%?W!s-%@8!~z'2iO3Q2jO!$@32!w3N!#eWB32Q38!#rC23^!w3H>Q1^f0!#4a+!wE/1!#cl5lenf7!w=W!wx'@!#\l=AQ3rfI!#_@H!#`m'!#_L'!#_O'mO1O1S5L!#_T0!s$'S5M!#_\+5M!#_\+5N!tJ,!#]L4LO2S5O!#5O%!#[P%1m!x\&VS5PQ1]!sf$adrO3Q1!#4=%3O2O2O3Q3tg01A_S5QfAf0O3S5R!#7['!#_y@BQ3wfJ!v3<5!#P9%5S!sK,!u443}O2S5T!u46Q!u/%J!u/>Q5QfB!#_wTR!#:^CR!#XTC!v,6DQ3wfL!#`V'5U!v0-5S!s@,!uz/!up?L!upBD!#_P<EQ3wfM!#_N55S!s=,!tV/!#b,&!tV7M!tVBE!#_cLV!w@DV!#_cPGQ3wfO!#_a55S!s=,O!#_R3!z3$V!ui=P!uiBH!#`$8!s}$W!s}=Q!s}BI!#`VJZ!vfDZ!#`VN!u-$X!u-=S!u-BL!#a/0M!#aP%!#M5,w!#M5'5YfE!#a2%xO2S5Zf0Q3x!#M883xO3S5[!#L@,x!s:&\!sN-<!s:&]!s:->!s:&^!s:,!#Z`+4!#`z&5_!sM$!sJ7R!sJ+`!sJ<1!#bA+S5a!sW+b!sW24A!s73E!sy>5aO1S5c!st+d!sR<9!sJ+e!tq?8O1S5f!sR+g!t[3J!s73L!s73N!s73Q!s73S!s73U!s73W!wW&h!s:-Y!s:&i!s:-[!s:&j!s:-]!s:&k!uX72Q12!vS&lO!#fk'5m!w%?!sO/n!sO<2Q5c!sO-o!sx?!sO/p!sO%!#`v<!s$;S5qO2S5rO2S5s!#QR3s!#QR+5[Q5rQ4hQ5\Q5q!#`0&!|]$t!#`'$Z2H!}#%Z!s+$X!#PnE3xQ5QO3eS5uO2S5v!#_~1GO!#lZ$S5wg01BjS5xf\f:fVQ4h!sO$ZfV!#oT0\O3S5yO3!sD'g01DBS5z!sI1O3Q2>Q1ZQ5yO2O3f[!#O<$!#?[;;Q5NfW!#?[4!#vG&W!#<U7O!#S2%LO2O3S5{!#;@,sQ1IO3S5|!#7t,EQ1?f]Q1D!$pr$!#xt54@!%+J+4@!%+J$5}O2S5~!sb%5}!sb=D!sb-D!sb%60O2S61!sb%60!sb=I!sb-I!sb&2O2S63!sb&2!sb=!%0C,4!%0C%64O2S65!sb&4!sb=M!sb-!#Eq$S66O2S67!sb&6!sb=P!sb-P!sb&8O2S69!sb&8!sb=R!sb-R!sb&:O2S6;!sb&:!sb=!%16,4!%16%6<O2S6=!sb&<!sb=V!sb-V!sb&>O2S6?!sb&>!sb=X!sb-X!sb&@O2S6A!sb&@!sb=Z!sb-Z!sb&BO2S6C!sb&B!sb=\!sb-\!sb&DO2S6!{6&6!{6%3tg01ELS6F!$&e$S6G!#4IBi2[2r!#3X$[!#J2?<Q5SfX!}U=X!#G+:?f<!#?o$6HO3S6I!}X-y!}X%6J!ul24!xv$KQ1?f^!s3$!v644AO2S6L!sH&A!sH7EO2S6M!sH&E!sH7JO2S6N!sH&J!sH7LO2S6O!sH&L!sH7NO2S6P!sH&N!sH7QO2S6Q!sH&Q!sH7SO2S6R!sH&S!sH7UO2S6S!sH&U!sH7WO2S6T!sH&W!sH7YO2S6U!sH&Y!sH7[O2S6V!sH&[!sH7]O2S6W!sH&]!z2&Q6F!$/d$S6X!z,C!z#%!#G0F`!#G0C`!#O2V>Q5SfZ!{,=Z!{,=>!#v&%S6YQ1_Q!zt/!zj%`!zj4!z`%`!z`4!zV%`!zV4!zL%`!zL4!zB%`!zB4!z8%`!z84!z-%`!z-4!y|%`!y|4!yr%`!yr4!yh%`!yu&Z!sA0U!sA&!yn$[!sA0V!sA&!yg$\!sA0W!sA&!y`$]!yV+>!yV%^!yTA!#Rp6?Q5Sf[!#Rp4!x?'[!#Rt:?f?!#4F%_O3S6`!sD,44!#4F%a!s:,1?f1!#4F%bQ1?fa!#4F61!#4F%c!sH&A!sH7EO2S6d!sH&E!sH7JO2S6e!sH&J!sH7LO2S6f!sH&L!sH7NO2S6g!sH&N!sH7QO2S6h!sH&Q!sH7SO2S6i!sH&S!sH7UO2S6j!sH&U!sH7!yO$k!sH&!s3$l!sK5!yY$m!sK&!s3$n!sK5!yc$o!sK&!s3$p!sK5!ym$q!sK&!s3$r!yz+?f1O3S6s!yxC!#4JDd!#4JCd!$8yR5Sf]!#X<4!{'']!#4D7!|u$B!#4D't!sA,45!{$&u!v?04!{$&vQ1?fd!{$74!{$&w!sH&A!sH7!{$$x!sH&E!sH7!{$$y!sH&J!sH7!{$$z!sH&L!sH7!{$${!sH&N!sH7!{$$|!sH&Q!sH7!{$$}!sH&S!sH7!{$$~!sH&U!sH7WO2S70!sH&W!sH7YO2S71!sH&!s3$!sK6[O2S73!sK&!s3$4!sK5]O2S75!sK&!s3$6!z}+Bf4O3S77!z}C!y5+WQ1?fC!y5'78!y5-6!y5%79!tO05!y5%7:Q1?fe!y575!y5%7;!sH&A!sH7EO2S7<!sH&E!sH7JO2S7=!sH&J!sH7LO2S7>!sH&L!sH7NO2S7?!sH&N!sH7QO2S7@!sH&Q!sH7SO2S7A!sH&S!sH7UO2S7B!sH&U!sH7!y5$C!sH&W!sH7!y$$D!sH&!s3$E!sK5!y$$F!sK&!s3$G!sK5!y$$H!sK&!s3$I!y5+Cf5O3S7J!y3A!#52Dh!#52Ch!#b`H5XQ1?fE!z>+K!uD08Q!#b%$!zE$L!sA2!zE%MQ1?fh!zE78!zE&N!sH&A!sH7!zE$O!sH&E!sH7!zE$P!sH&J!sH7!zE$Q!sH&L!sH7!zE$R!sH&N!sH7!zE$S!sH&Q!sH7!zE$T!sH&S!sH7!zE$U!sH&U!sH7!zE$V!sH&W!sH7!z8$W!sH&Y!sH7!z5$X!sH&!s3$Y!sK5!z5$Z!sK&!s3$[!zB+Ff8O3S7\!zBA!sv'5Z!xm&]!t209!xm&^Q1?fi!xm79!xm&_!sH&A!sH7!xm$`!sH&E!sH7!xm$a!sH&J!sH7!xm$b!sH&L!sH7!xm$c!sH&N!sH7!xm$d!sH&Q!sH7!xm$e!sH&S!sH7!xm$f!sH&U!sH7!xm$g!sH&W!sH7!xm$h!sH&Y!sH7!x`$i!sH&!s3$j!sK5!x`$k!sK&!s3$l!xm+Gf9O3S7m!xk?!#4/Dl!#4/Cl!#oiK;!#3l-n!uB0<!y}&oQ1?fl!y}7<!y}&p!sH&A!sH7!y}$q!sH&E!sH7!y}$r!sH&J!sH7!y}$s!sH&L!sH7!y}$t!sH&N!sH7!y}$u!sH&Q!sH7!y}$v!sH&S!sH7!y}$w!sH&U!sH7!y}$x!sH&W!sH7!y}$y!sH&Y!sH7!yp$z!sH&[!sH7!ym${!sH&!s3$|!yz+Jf<O3S7}!yz?!st-=!xT&~Q1?fm!xT7=!xT%80!sH&A!sH7EO2S81!sH&E!sH7JO2S82!sH&J!sH7LO2S83!sH&L!sH7NO2S84!sH&N!sH7QO2S85!sH&Q!sH7SO2S86!sH&S!sH7UO2S87!sH&U!sH7WO2S88!sH&W!sH7YO2S89!sH&Y!sH7[O2S8:!sH&[!sH7]O2S8;!sH&!s3$<!xT+Kf=O3S8=!xR=!#3NDp!#3NCp!#3NK?!y]%8>Q1?fo!y]7@!y]&?Q1?fp!y]7@!y]&@!sH&E!sH7!y]$A!sH&J!sH7!y]$B!sH&L!sH7!y]$C!sH&N!sH7!y]$D!sH&Q!sH7!y]$E!sH&S!sH7!y]$F!sH&U!sH7!y]$G!sH&W!sH7!y]$H!sH&Y!sH7!y]$I!sH&[!sH7!yP$J!sH&!#bq-Nf@O3S8K!yZ=!so-A!x,&LQ1?fq!x,7A!x,&M!sH&E!sH7!x,$N!sH&J!sH7!x,$O!sH&L!sH7!x,$P!sH&N!sH7!x,$Q!sH&Q!sH7!x,$R!sH&S!sH7!x,$S!sH&U!sH7!x,$T!sH&W!sH7!x,$U!sH&Y!sH7!x,$V!sH&[!sH7!x,$W!sH&!x,/OfAO3S8!#gx9!~_Gt!~_Dt!~_LC!y6&YQ1?fs!y67D!y6&ZQ1?ft!y67D!y6&[!sH&J!sH7!y6$\!sH&L!sH7!y6$]!sH&N!sH7!y6$^!sH&Q!sH7!y6$_!sH&S!sH7!y6$`!sH&U!sH7!y6$a!sH&W!sH7!y6$b!sH&Y!sH7!y6$c!sH&[!sH7!y6$d!sH&!y6/RfDO3S8e!y6;!sm-E!wa&fQ1?fu!wa7E!wa&g!sH&J!sH7!wa$h!sH&L!sH7!wa$i!sH&N!sH7!wa$j!sH&Q!sH7!wa$k!sH&S!sH7!wa$l!sH&U!sH7!wa$m!sH&W!sH7!wa$n!sH&Y!sH7!wa$o!sH&[!sH7!wa$p!sH&!wa/SfEO3S8q!w_9!}oEx!}oDx!}oLG!xj&rQ1?fw!xj7H!xj&sQ1?fx!xj7H!xj&t!sH&L!sH7!xj$u!sH&N!sH7!xj$v!sH&Q!sH7!xj$w!sH&S!sH7!xj$x!sH&U!sH7!xj$y!sH&W!sH7!xj$z!sH&Y!sH7!xj${!sH&[!sH7!xj$|!sH&!xj/VfHO3S8!#Hn7!sk0I!w=&~Q1?fy!w=7I!w=%90!sH&L!sH7NO2S91!sH&N!sH7QO2S92!sH&Q!sH7SO2S93!sH&S!sH7UO2S94!sH&U!sH7WO2S95!sH&W!sH7YO2S96!sH&Y!sH7[O2S97!sH&[!sH7]O2S98!sH&!w=/WfIO3S99O!}#X|!}#D|!}#LK!xF%9:Q1?f{!xF7L!xF&;Q1?f|!xF7L!xF&<!sH&N!sH7!xF$=!sH&Q!sH7!xF$>!sH&S!sH7!xF$?!sH&U!sH7!xF$@!sH&W!sH7!xF$A!sH&Y!sH7!xF$B!sH&[!sH7!xF$C!sH&!xF/ZfLO3S9DO!|[AM!vq&EQ1?f}!vq7M!vq&F!sH&N!sH7!vq$G!sH&Q!sH7!vq$H!sH&S!sH7!vq$I!sH&U!sH7!vq$J!sH&W!sH7!vq$K!sH&Y!sH7!vq$L!sH&[!sH7!vq$M!sH&!vq/[fMO3S9NO!|7Up+01A!|:C!sK$!|=@S9O!|@/O!x'&PQ1?p+01@!x-7P!x-&Q!sK&!#JG%9R!sN5!x4$S!sN,!s6$T!sN5!x:$U!sN,!s6$V!sN5!x@$W!sN,!s6$X!sN5!xF$Y!sN,!s6$Z!sN5!xL$[!sN,!s6$\!sN5!xR$]!sN,!s6$^!sN5!xX$_!sN,!s6$`!x^+^fPO3S9a!|O@Q!vm&b!sm&B!s6&c!t=2Q!vm&d!sN,!s6$e!sN5!vm$f!sN,!s6$g!sN5!vm$h!sN,!s6$i!sN5!vm$j!sN,!s6$k!sN5!vm$l!sN,!s6$m!sN5!vm$n!sN,!s6$o!sN5!vm$p!sN,!s6$q!v}+_fQO3S9r!|[XE!|[GE!|[Bs!|[/S!x#&t!u#&D!#5A6T!w|&u!sK&!#Hg%9v!sN5!w|$w!sN,!s6$x!sN5!w|$y!sN,!s6$z!sN5!w|${!sN,!s6$|!sN5!w|$}!sN,!s6$~!sN5[O2S:0!sN,!s6$1!sN5]O2S:2!sN,!s6$3!x4+bfTO3S:4!|1>U!vC%:5!sk&F!s6&6!t;2U!vC%:7!sN,!s6$8!sN5UO2S:9!sN,!s6$:!sN5WO2S:;!sN,!s6$<!sN5YO2S:=!sN,!s6$>!sN5!vC$?!sN,!s6$@!sN5!vC$A!sN,!s6$B!vS+cfUO3S:C!{_VI!{_GI!{_A:D!{_/W!wU&E!t}&H!#=X6X!wR&F!sK&!#F{%:G!sN5!wR$H!sN,!s6$I!sN5!wR$J!sN,!s6$K!sN5!wR$L!sN,!s6$M!sN5!wR$N!sN,!s6$O!sN5!wR$P!sN,!s6$Q!wb+ffXO3S:R!{5<Y!uq&!#;o&J!s6&!#;o2Y!uq&U!sN,!s6$V!sN5!uq$W!sN,!s6$X!sN5!uq$Y!sN,!s6$Z!sN5!uq$[!sN,!s6$\!sN5!uq$]!sN,!s6$^!v%+gfYO3S:_!zcTM!zcGM!zcB`!zc/[!w'&a!t{&L!#Ds6\!w$&!#<z&!#E'%:c!sN5!w$$d!sN,!s6$e!sN5!w$$f!sN,!s6$g!sN5!w$$h!sN,!s6$i!sN5!w$$j!sN,!s6$k!w8+jf\O3S:l!z9:]!uG&m!sg&N!s6&!$@C2]!uG&o!sN,!s6$p!sN5!uG$q!sN,!s6$r!sN5!uG$s!sN,!s6$t!sN5!uG$u!sN,!s6$v!uW+kf]O3S:w!ygRQ!ygGQ!ygBx!yg/_!vY&!#<h&!#F,$!uF/6Z!sA&!#Ay%:!#='/6[!sD,!vR${!sD0\!sD,!vH$!#=?/6]!sD,!v>$}!v>+nf`O3S:~!xm56!#Bx&R!t]%;0!sy0n!sD,YO2S;!#=`/6p!sD,[O2S;!u_1r!sD,]O2S;!#=t+ofaO3S;4!wsPU!wsGU!wsA;5!ws/c!ui&6!tw&!#AE$!u:/7!#@0&!#=c%;7!sD04!sD,!uv$!#?9/76!sD,!uv$9!uv+rfdO3S;:!wS37!#;s&V!t=&;!sw0G!sD,!t=$!#?X/7I!sD,!t=$=!t=+sfeO3S;>!w3NY!w3GY!w3B?!w3/g!uI&@!tu&!#<q$!u80!#9y&!#9a%;A!sD0[!sD,!uV$!#A-+vfhO3S;C!vk2!#5f&Z!su&D!su0l!sD,!su$E!su+wfiO3S;F!vKL]!vKG]!vKBG!vK/k!u%&!#@~&!#8Y$!u60|!sA&!#5s%;!$Ap+zflO3S;J!v'/8<!sU&!$]~$S;K!sU+{fmO3S;L!ucJa!ucGa!ucBM!uc/o!ta&!#BC&!$YD$!tn+~fpO3S;Og01FVS;P!tsGd!tsG!$R2>fqQ;P!t/>c!t/4!#cA%r!%i^4;Q!x#/1?frQ3}O2Q41O3S;R!t_,cfr!t_4!xl%2A!tQ5b!tQ2S;S!tT+q!tT&!sd$!sG,!#Dz2q!$[w$;U!tZ&V!tZ,bfqO2S;W!&qz%!tU%1xO3S;XO2S;YO2g01G0S;ZQ1]Q!tJ,p+01TQ3!tI3[Q;Tp+01PQ!sW&[!sW/@Q5S!sW0Q;T!zW$6O6Q2AQ;VQ;Y!%'>'!sX%!u1%\!s9$>!%'D$41!%'D';]!sU'!%+Z9!t='!%+]5Q;]Q5D!&gM1!sU,!%vc0!sL'!vs&!t<>]!t<9S;^!s]0f0!s<%_O3i2\1l!uG$\!&f-&!%g;&!%Ja&!sc2!t{,]!t{+f0!&iJ$O!%Jx'Q2!t{5!u\6!%?y'!se'!un&p+01EO6Q2!y@$X!s[%+01YO2O6Q;\fwO6Q;Ufi!x'&WQ;XQ49!$}U$f0g01H=O3S;`!%%q,:f!z@$a!s9,3xf1!%&x/<!s62>!s62A!s62E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!%&\BS;bQ!}g+tf!s8$c!{k&ef!xC$!#6K$!vd%2O3S;dQ5D!s6%Q49!sd,vf0O2S;e!sd&g!%P{$i2]2r!%z7$]fef3f0O!&oG$H!&nj$!wV-2!wV2!s61>!s62A!s62E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!wVEf!v203O3S;g!v503!v52!s61A!s62E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!v5AS;!%0%$!y}&4O2S;i!y}+4!zc03xf4O3S;j!zc&3xQ!zc/x!zc%k!sd&i!%X`,!#7y'I!#8C-!sN&Q3x!sO+0g01IPS;l!#8~+h!$MP&p+01fO4Q1?fw!%3Q$;mfkO6f5!{_;4<f4!x@2!s61A!s62E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!x@C!%lt-<f5O3S;o!u{05!u{2!s61E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!u{?S;pQ!zU-6O2S;!#Wy&if6!#6x0<f6O3S;r!#6x&<Q!{;/z!{;%!#X7&k!{;7!s@$HQ4<O2S;t!{H5k!sA$!#@o+u!s_0\!s_&vQ!s?2j!s?&w!s?$!#>r$wO2Q;vp+01S!tx$!%sM7<O3S;x!xs/!s:&y!xt/!s:&z!xx/!s:&{!x|/!s:&|!s:,3}!s:&}!sN-H!s:&!%mC,2;!s:%<!%mC-J!s:&!}]/L!s:&!%mC-N!s:&!yp0!s:&!%mC-S!s:&!%mC,4U!s:&!%mC-W!s:&7!s:-Y!s:&8!s:-[!s:&9!s:-]!s:&:!%lA-<;!z=<<<O2S<=O2S<>!%A[2<>!%A[+;xQ<=Q4hQ;yQ<<!%s/&!sc$?O3O3S<!%dE$!%AXL4<Q3uO3S<AeS<B!#C\$tf~!yB3!y4/3x!uT&C!s@$!y:$!y+/5_!sF$!s7-`!s73b!s7+!yQ%!yC/5d!sT3e!s73g!s7+!y+%!xv%!xh%!xZ%!xL%!x>%!x0%!wz%!wl%<:!ss-m!t+3n!s73o!s73p!s7%!%G4RS<DO2S<EO2S<FO2S<G!xZ4G!xZ1FQ4gQ<CQ<E!xc'DQ!xX%O3S<H!xZU5QO3S<IeS<J!%q&$?fy!yW&Kf8!xd4!xJ-;}!uf&S<LO2S<M!u24M!u2'!tx%L!tx$S<N!ttU6FO3S<OeO2S<PO6f7!#=F;>f6!#89/A!s62E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!#:9?<Q!uf07O3S<R!ui07!ui2!s61J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!&2P=<SQ!#<<,8O2S<T!#<<'8!#<z0>f8O3S<U!#<z&!s<$!sd+|f0O2S<V!sd&m!#<z;JQ4>O2S<W!#<z4m!sA$!#<z'<X!s_0^!s_&YQ!s?2l!s?&Z!s?$!t_$<ZO2Q<Yp!#gN$>!#<z9>O3S<!%[e,4<!s:&!%[e->!s:&!%[e-A!s:&!%[e,4E!s:&_!s:,3}!s:&!#TA-H!s:&!#TB,2;!s:&b!sN-J!s:&c!s:-L!s:&d!s:-N!s:&e!s:-Q!s:&!#Mj,4S!s:&!#Mk-U!s:&!%YL-W!s:&!%YL-Y!s:&!%YL-[!s:&!&5%-]!s:&l!#<z/!$rH9S<nO2S<oO2S<pO2S<q!#5=3q!#7I+<[Q<p!s/$\Q<oQ4hQ<]Q<n!#=-&!xo$r!#7T&s!#5^R>!#=0%teS<uO2O6Q<Wp!$8v$!yS1<!%b+0!ue%v!s@$!yK$!y=/5_!sF$!s7-`!s73b!s7+!yb%!yT/5d!sT3e!s73g!se,!y=$!y/%!xy%!xk%!x]%!xO%!xA%!x3%!w}%<!&9r,5m!t+3n!s73o!s73p!s7%!#=3PS<wO2S<xO2S<yO2S<zO2S<!&7H3<{!xk1z!s/$vQ<y!xt'x!xt'wQ!xi'O3S<|!xkU!#=A$}eS<~!#=A&{!yj%=0f:!xr4!xX-<`!ut$S=1O2S=2O2S=3!u@3=3!u@-\Q=2!u-&=1!u-&S=4!u&U6FO3S=5eO2S=6O6f9!#=O;A!%j}$!s6+E!s62J!s62L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!#:T==!#JF-Af9O3S=!#JE-Ef9!uW2!s61L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!uW;S=!#<E/:O2S=:!#<E':!#='0Af:O3S=;!#='&AQ!#='-~f0O2S=!#;o&o!#='-fif;!yI<Ef:!v`2!s61L!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!v`==!uB0;O3S=>!uE0!&?B1!s62N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]f;!uE<S=?Q!x?-<O2S=!#~+&of<!x}1Ef<O3S=A!x}'EQ!x}-p+01A!y$%B!s5%21!y$0gf=!y$<Jf<!vQ2!s61N!s62Q!s62S!s62U!s62W!s62Y!s62[!s62]f!#O}<S=C!u00=O3S=D!u30=!u32!s61Q!s62S!s62U!s62W!s62Y!s62[!s62]!s6$!u37S=EQ!wv1>O2S=F!wv+>!x_1Jf>O3S=G!x_'JQ!x_2C!x_%!$%%%23!x_0ef?!x_<Lf>!vB2!s61Q!s62S!s62U!s62W!s62Y!s62[!s62]f!#?A:S=I!tv0?O3S=J!ty0?!ty2!s61S!s62U!s62W!s62Y!s62[!s62]!s6$!ty5S=KQ!wR1@O2S=L!wR+@!x;1Lf@O3S=M!x;'LQ!x;2E!x;%!$'Y%25!x;0cfA!x;<Nf@!v02!s61S!s62U!s62W!s62Y!s62[!s62]!s6$!v07O!td0AO3S=P!tg0A!tg2!s61U!s62W!s62Y!s62[!s62]!s6$!tg3S=QQ!w-1BO2S=R!w-+B!wo1NfBO3S=S!wo'NQ!wo2G!wo%!#SR%27!wo0afC!wo<QfB!uv2!s61U!s62W!s62Y!s62[!s62]!s6$!uv5U!tR0CO3S=V!tU0C!tU2!s61W!s62Y!s62[!s62]!s6$!tU1S=W!vb2DO2S=X!vb+D!wK1QfDO3S=Y!wK'QQ!wK2I!wK%!$C`%29!wK0_fE!wK<SfD!ud2!s61W!s62Y!s62[!s62]!s6$!ud3!#Vw-!${R$=!#Vv-UfE!tC2!s61Y!s62[!s62]!s6$!tC/S=]!v>2FO2S=^!v>+F!w#1SfFO3S=_!w#'S!w#3K!w#%`!sg&!&S,-]f]fG!w#<UfF!uR2!s61Y!s62[!s62]!s6$!uR1a!t-0GO3S=!#YE-WfG!t12!s61[!s62]!s6$!t1,S=c!ur2HO2S=d!ur+H!v[1UfHO3S=e!v['U!v[3M!v[%!$P}%2=!v[0[fI!v[<Wf!&ds1!s62[!s62]f!&dp1=!#[I-!$xa$=!&5n/fI!sw2!s61]!s6$!sw'S=i!uN2JO2S=j!uN+J!v71WfJO3S=k!v7'W!v73O!v7%!$D8%2?!v70YfK!v7<YfJ!u-2!s61]!s6$!u-,!&k'-YfKO3S=!#}4-[fK!se2K!se+S=o!u&2LO2S=p!u&+L!uk1YfLO3S=q!uk'Y!uk3Q!uk%!$N[%2A!uk0WfM!uk<[fL!tt2L!tt-s!sP0MO3S=t!sS0M!sS&S=u!t^2NO2S=v!t^+N!uG1[fNO3S=w!uG'[!uG3S!uG%x!sg&C!uG0UfO!uG<]fN!tb+!#{Z-]fOO3S=zQ3I!t72PO2S={!t7+P!tx1]fPO3S=|!tx']!tx3U!tx%!$jd%2E!tx0SfQ!tx23I!#hK/bfQO2S=~!s8$>!#iD,2EfR!so+0S>0!s]/26!s]$>1Q!s>2D!s>%2!s>$!ts$>2O2Q>1p+01mfQ!#i@7fQO3S>!xt/<!s9%!#|z->!s9%!#|y-A!s9%!#|x-E!s9%!#YW,3}!s9%!#YW-HfQ!z3/2;!s614J!sY%!#}=-L!s9%!#x\,4N!s9%!'%r,4Q!s9%<!s9-S!s9%!#U$-U!s9%!#U$-W!s9%!'%k,4Y!s9%@!s9-[!s9%A!s9-]!s9%B!#F'5!s$7!#`j2!so,:fSO3S>!#Q0-<!s9%!#Q0->!s9%E!s9-A!s9%!'&r,4E!s9%!'&q,3}!s9%H!sL-HfS!wL2S!wL2!sY$!#MC0!s9$!#MC0!s9$K!s9-Q!s9%L!s9-S!s9%M!s9-U!s9%N!s9-W!s9%!#IZ-Y!s9%!#IZ-[!s9%!#vj-]!s9%R!wLK!wC$g01IlS>S!sn-:fUO3S>T!s9-<!s9%!#F_->!s9%!#F_-A!s9%!|e/E!s9%X!s9,3}!s9%Y!sL-HfU!wK2U!wK2!sY$Z!s9-L!s9%!#D--N!s9%!#D--Q!s9%!#s}-S!s9%!#s|-U!s9%!#mM,4W!s9%!#sz-Y!s9%!#AY-[!s9%!#AY-]!s9%c!wKJf!+6O&!#i,KfQ!&sI$S>dO2O6Q=~p+01Y!#5+1!#4w-3x!}U%e!s?$4!s+$!#4p,5_!#4#05`!s62b!s6'!#5;$!#5--5d!sR2e!s62g!sb+9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$!'6U,5m!t&2n!s62o!s62p!s6$!wNI!s$3!#4Q5!#4D-3x!|z%!s?%D!s+$!#4=,5_!#3L05`!s62b!s6'!#4`$!#4S-5d!sR2e!s62g!sb+I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$&j,5m!t&2n!s62o!s62p!s6$!vqZ!vh%!#3q$!#3d-3x!|B%g!s?$U!s+$!#3],5_!~l15`!s62b!s6'!#4$$!#3s-5d!sR2e!s62g!sb+Z!s+$[!s+$\!s+$]!s+$^!s+$!~z$!~m%!~`%!~S%>!$#?,5m!t&2n!s62o!s62p!s6$!vkY!#3>W!&Uq$>h!#wE%p+01T!#Aa$ifR!#3G2!#3-,>8!tt+!{~7!{e->H!sP,!x]0!xD->Y!sJ+!u<X6FO3eO2S>jO6i2^3Hi!+Hg$^f0O1n200!&rw%21100!&s6$!sFP1!sF~!sF~!sF~!sF~!sFo!s+$]Q;Wep+01YO4!s$'i2_2K!#Jb$_i2`3W27!s3$`!&yL&1!y&%!'$y/012Hi2a3W!+LB%a!sS+1!sS;b3W!+Lu%b!sSEc3W!+MP%c!sSEd3W!+N'%d!sSEe3W!+N^%e!sSEf3W2!'C=$f!sSEg3W2!s3%g!sSEh3W19!s3$h!sSEi3W18!s3$i!sSEj2W!t#%j!'-&>!sR%k3W8!'X4$k!sSEl2W!v&%l!sREm2W!w'%m!sREn3W1!s3%n!sSEo2M!xY%o!v$C!s+$[!sx712;!sL$2129i2p2T!'&1$pi2q2K!u,%qi2r2V!s2%r!t8+!{o<s2M!sR%s!wfEt2r!sR%t!tjEu3S1!tk%u!sY$Yf0O1Q5Cg01JK!$rP$G!$pH$!'70-Q5IQ5Kf?p,1af5f4f3!'07%4H!+Vv'!'+=B@Q3r!'8Y&O!'+=>1!'+C31Q!'ek$!'+'3>k!'+'+>k!'+'+>l!t8,!$tW1!'bQ'AQ5lO1S>m!&a7+>m!&a7$>nO2!'`y'K^p,1aO1O2S>o!ss=3!ss$p!ss-!'gH$S>q!ss-Lh!ss,!%42/5OQ5F!t+5!'G-'!s>2!'?f'!&yC$@!'$e&!s$'!xJ$!',`@AQ3w!'0m=!vy$O3S>s!'/n>!ut$!va$O3S>tO2Q>oO3S>u!sO9!'gn%>vO2Q>rO3S>w!uy-T!uy$S>x!sc2!'QA$QO3S>y!sA2!'?e$VO3S>zQ5R!uy5!%#qEf!%6zCfQ!%`rC!w#6CQ3wfK!w#6>s!s=,!t7%!vN%!v'%!uu%!u`%>z!xO&C!xO3!t=,!'/Z,1Q>s!'/Z81?f1Q!wf+!s>3!wU'!s>,3~!zM51!wO,!s>2!wL+!t|&Df1!t|/!wJG!%6QCfU!wJC!sw1FQ3wfN!wD43Q>s!s=,!u@24!vA:4!vA75V!vA54!vA:4!vA4Gf4!vA1!sT-5!tU:5!tU8W!tU55!tU:5!tU4Hf5!tU,!wnG!%74CfY!%j-K7!u^:8!u^7!&LG$}O2!ue58!ue:8!ue4Kf8!ue/!sR-9!tB747!t;59!t;:9!t;4Lf9!t;'!vxG!%7aCf]!vxL;!uD76H!uD5<!uD:<!uD4Of<!uD,!sP-=!w[:=!t$:=!t$4Pf=!%/S%!vDF!%8BCfa!vDI6_!u&5@!']k$>{!u,25E!t~/Sf@!t~'!sb-A!uf:A!'S\$>|!si/TfAO!'=UIe!ugDe!y,LC!tr:D!wZ4WfD!'<[3E!sL4XfEO!'<&Gi!u;Di!u;LG!tU4!#~{%!';Q&\!$}6$5YfTQ1?fI!s5&!'0k/I!'0k+g01N!%3T%g01NWS>}!+;l%c!#F{%>}O2S>~Q1`Q>}!'Og&S?0!sM%>~Q?0!u{Go!u{Do!u{C>~g01Oa!sv%h!so%!#Hv-fgff!#Hz$!#Hi&Mp,1af9f5fEfAfQf0OB!tz-!tq3NQ>lfi!to'S?1!#@D,5N!s@,!|'0O!%7d5fi!%:?5!uM$3!'&%$Q2S?2fN!'Jg0O!#F->OQ>sfj!tj,3!tj/S!s@,!tj0T!tj7j!tj?Q?2fO!'LNTr!xKDr!%E_@?4!#Du9QQ>sfl!un,5!un1l!unMl!unCQ!'LL<RQ>sf!%Cg+?6!s@+1Q5S!s@,!tT/!'LO2!tT%m!tTCRf!'LJKv!w<Dv!w<B7!#Dg3TQ>sfo!u`,8!s@+3Q5S!s@,!w60V!u`7p!u`CUf!'LA1!'L72!sn%q!snCVf5!#7-Hz!vNDz!vNB9!#71'!'L'2!tz%s!tzCY!'K~0Z!%5O$?:Q5!%G|+fm!#7i'eQ?:fAQ3xQ5!$hr$!'L'6!'Ka$!'KS$5^!$2g&?;O2S?<!#ja2?<!$y>+5\Q?;Q5tO3S?=!u[$!'CBO?2O3S?>!'m5$5wQ5xf|f:fv!'B}+v!'B}0|O3S??O!'B}&vQ!'Bx/|!'Bx,??O2O3f{f!'BxEw!x=,!~x'!%Oa&w!zl1!'Bc$!'BU4}!'BU3!'B1$}!'B13!'Ae$}!'Ae3!'AA$}!'AA3!'@u$}!'@u3!'@Q$}!'@Q3!'@,$}!'@,3!'?a$}!'?a3!'?=$}!'?=3!'>q$}!'>q3!'>M$}!'>M3!'>%$}!'>%3!'=]$}!'=]&!'=LD!yA$!'=FEx!w{=x!w{1!'=-$!'5&4~!&X{3!'5&$~!&MZ3!'5&$~!&C%3!'5&$~!&9@3!'5&$~!&0;3!'5&$~!%~v3!'5&$~!%vU3!'5&$~!%o03!'5&$~!%h_4T!s>&!%d&1!'5#$~!%`53!'4|$~!%]$3!'4y$~!%Z[&!';BK!&3C$!':9:z!wx=z!wx2!'9|8p!$v[$!w{7!sA&!w~7!sA&!x%7!sA&!x+7!sA&!x/5!&5,06QQ!&4n06RQ!&4W06SQ!&4@06TQ9!'9e2!&3j06VQ!&3S06WQ9`O3Q!'9;[{!wA4!'9;'{!wA2`!s+$!'8m,6!&4#,!wA3c!sA,!wA3!&45,!wA3e!sA,!wA3!&4C,!wA3gQ!&5I06hQ!&5206iQ!&4s06jQ!&4\06kQ!&4E06mQ!&4-06oQ!&3o06qQ9qO3Q!'6ZC9s!'5Q8}!wA4!'5Q'}!wA2t!s+$!#fy,6!$Gq%1E!wA5!&2W,!wA3x!sA,!wA3!&2e,!wA3z!sA,!wA3!&2s,!#4h2|Q!&4I06}Q!&4206~Q!&3s070Q!&3\071Q!&3E073Q!&3-075Q:3O3Q!'3$F!'2k$!'2]-7!$u_&F!vd47!&1p,!vd27<!sA,!vd27!&1~,!vd27>!sA,!vd27!&24,!vd27@Q!&4Z07AQ!&4C07BQ!&4+07CQ!&3m07DQ!&3V07FQ!&3?07HQ:BO3Q!'0WA:Df0Q!'/9$!'-|-7!#6J&I!vd5!&/z,!vd3O!sA,!vd3!&00,!vd3Q!sA,!vd3R!sA,!vd3S!sA,!#<717TQ!&3O07UQ!&3807VQ!&2y07WQ!&2b07XQ!&2K07ZQ:QO3Q!','D!'+u-7!$^y%1J!vf5_!sA,!vf3`!sA,!vf3a!sA,!vf3b!sA,!vf3c!sA,!vf3d!sA,!vf3eQ!&4407fQ!&3u07gQ!&3^07hQ!&3G07iQ!&3007kQ:^O3Q!'&|?:`f0Q!'%^-7!&-9&M!vf5p!sA,!vf3q!sA,!vf3r!sA,!vf3s!sA,!vf3t!sA,!vf3u!sA,!vf3v!sA,!#Cb17wQ!&3U07xQ!&3>07yQ!&3#07zQ!&2h07{Q:kO3Q!'#rH7~!t[&N!vh480!sA,!vh281!sA,!vh282!sA,!vh283!sA,!vh284!sA,!vh285!sA,!vh286!sA,!vh287Q!&4f088Q!&4O089Q!&4808:Q!&3y08;Q:vO3Q!&~-=!&2T,8!#8L&P!vh5!#8L&Q!vh5@!sA,!vh3A!sA,!vh3B!sA,!vh3C!sA,!vh3D!sA,!vh3E!sA,!vh3F!sA,!#K918GQ!&4e08HQ!&4X08IQ!&4K08JQ:}O3Q!&{FF8!#IS&R!vU5M!sA,!vU3N!sA,!vU3O!sA,!vU3P!sA,!vU3Q!sA,!vU3R!sA,!vU3S!sA,!vU3TQ!&6]08UQ!&6P08VQ!&6C08WQ;3O3Q!&yn;!&5$,8!&0N&T!vU5!&9k&U!vU5[!sA,!vU3\!sA,!vU3]!sA,!vU3^!sA,!vU3_!sA,!vU3`!sA,!vU3a!sA,!#RB18bQ!&7908cQ!&7+08dQ;9O3Q!&w?D8!#KM&V!vB5g!sA,!vB3h!sA,!vB3i!sA,!vB3j!sA,!vB3k!sA,!vB3l!sA,!vB3m!sA,!vB3nQ!&9>08oQ!&9108pQ;=O3Q!&ux9!&7n,8!#;u&X!vB5!#;u&Y!vB5t!sA,!vB3u!sA,!vB3v!sA,!vB3w!sA,!vB3x!sA,!vB3y!sA,!vB3z!sA,!#X}18{Q!&:#08|Q;BO3Q!&sZB8!#<P&Z!v/490!sA,!v/291!sA,!v/292!sA,!v/293!sA,!v/294!sA,!v/295!sA,!v/296!sA,!v/297Q!&<9098Q;EO3Q!&rL7!&:v,9!#NQ&\!v/5!#NQ&]!v/5<!sA,!v/3=!sA,!v/3>!sA,!v/3?!sA,!v/3@!sA,!v/3A!sA,!v/3B!sA,!#_:19CQ;IO3Q!&p?@9!#<s&!'w;49F!sA,!ut3G!sA,!ut3H!sA,!ut3I!sA,!ut3J!sA,!ut3K!sA,!ut3L!sA,!ut3MQ;KO3Q!&oB5!&>@,!&m~'!'rm4!&mt'!'lb4!&mg'!'l[4!&mZ'!'lT4!&mM'!'lM4!&m@'a!ut5[!sA,!ut3]!sA,!ut3_!sA,!#e%$!&lb>!&lX'b!ua5d!sA,!ua3f!sA,!ua3h!sA,!ua3j!sA,!ua3l!sA,!ua3n!sA,!ua3p!sA,!ua&!&kFXe!&C>F!$11@S?@!yq,!#9o&!'k84!&k2'!'dz4!&j}'!'ds4!&jp'!'dl4!&jc'!'de4!&jV'e!vs4!&jI'e!vs4!&j<'e!vs'!&j,<!&i{'f!uD4!&in'f!uD4!&ia'f!uD4!&iT'f!uD4!&iG'f!uD5?!sA,!uD3A!sA,!uD&!&hvVi!y7G!$5,@S?A!y7+!&hl'!'cQ4!&hb'!'][4!&hU'!']T4!&hH'!']M4!&h;'!']F4!&h-'i!vV5P!sA,!vV&!&gj9!&g`'j!u#5U!sA,!u#3W!sA,!u#3Y!sA,!u#3[!sA,!u#3]!sA,!u#&!&fhTm!xUGm!xUBB!xU,!#J`&!'[p4!&fT'!'V;4!&fG'!'V44!&f:'!'V,4!&f,'!'U~4!&ex'm!v9+!&ei7!&e_'n!tb5o!sA,!tb3q!sA,!tb3s!sA,!tb3u!sA,!tb&!&dtQ21!wsF21!$?QH!&dg&20!uq4!&dg&2!+&d%?C!sD0[!sD,YO2S?!#Ey/!&dg&2!+&V%?!'t`/!&dg&2!+&O%?FO3Q!&d[>22!#|\4n!sA,!#|_2p!sA,!#|b2r!sA,!wD%!&dCP25!wBG5!wBI!&d6&2!'~c%?!#j[0!#:,%25!&`G44!sA,!&]=26!sA,!uW&!&c|;26!t$5G!sA,!t$3I!sA,!t$&!&cgM29!vWG9!vWJ!#JU%2!'tD%?H!tw0!#6E%29!u:5[!sA,!u:&!&cK92:!sc5l!sA,!sc&!&c9K2=!uuG=!uuJ!%a%&!'j'%?!#pr0!&c/%2=!tu+!&bx72>!sF+!&biI2!':YF2A!u;J!%^%&!'_i%?JO3Q;OQ!&bNG2D!tXGD!tX>!&bNA2C!t/2S?KQ!&b6&!&ay,2C!&ay82<!&ay62!,IY2S?L!$$?'!&ay,2<!sG,!#ut%!&aa,2BfqO2S?N!&aa+2<!&aa$?OO2S?PO2!&a'%!t,,p+024!&a\$!t+/QQ?Mp+020!sW'Q!#>T-aQ>s!sW2R!sW%1]!sW'R!sW/!&b5%!sW,Q?M!&b5&!&b7'?P!$A9%;\Q!&al8!&^Y&!sn$!-US3?SO2O2S?T!&am1?S!&aR>!sz+=!$CB9Q;_!%II%\!%Hn%?TO2!&_Z$28!t\%+029!&_Z8?NQ?OQ49Q!&_K$;aQ!&\5'!&\+&2E!&\+'!&[w7!&[n&2Gf!%l80!&[h2!&X_$;gQ!&U['!&UR&2G!&UR'!&UE7!&U<&2If!&7'5!&U<42I!&U</Q!&U7,2H!&U7,2FO4Q!&U,9!&R6$;oQ!&OD'!&O;&2I!&O;'!&O-7!&N}&2K!t|6!&Np52KQ!&Np/?U!%O6/i!&BA$?VQ!s?12<!s?&W!s?3J!s?&X!s?$!y&%XO2Q?!~A$3Q4<Q!&H|%?Vp!#t?$<Q!&CZ%!&I66!&Hz13IO2S?YO2S?ZO2S?[!$I;3[!&,5,CQ?Z!&C\%?Y!&EV%S?\!ub$!&C^O!$IF$]!$IF$<KQ!&Cc7!&@~$<RQ!&>F'!&>=&2K!&>='!&>07!&>#&2M!w|6!&=r52MQ!&=r/?^!w|0k!&0|$?_Q!s?12>!s?&`!s?3L!s?&a!s?$!w|%aO2Q?`p!#AN$>Q!&7p%?_p!#s>$>Q!&2=%!&8&:!&7n0!x#%bO2S?cO2S?d!x#4d!x#-vQ?c!&2?%?b!&2?%3I!&4G'S?e!x2S>!x2&f!x2%=0Q!&2F7!&/s$=8Q!&,M'!&,D&2M!&,D'!&,77!&,-&2O!#49/!&,-4!&&m$=>Q!&$Y'!&$P&2O!&$P'!&$C7!&$7'Q!t10!&$74!%~0$=DQ!%|-'!%{z'Q!%{z'!%{m7!%{a'S!#6O1!%{a2!%yl$=JQ!%w|'!%wp'S!%wp'!%wc7!%wW'U!t10!%wW4!%ut$=PQ!%t>'!%t2'U!%t2'!%s}7!%sq'W!t10!%sq4!%rH$=VQ!%p|'!%pp'W!%pp'!%pc7!%pW'Y!t10!%pW4!%o@$=\Q!%n-'!%mz'Y!%mz'!%mm7!%ma'[!t10!%ma4!%l\$=bQ!%k\'!%kP'[!%kP'!%kC7!%k7']!t10!%k74!%jD$=hQ!%iV'!%iJ']!%iJ'!%i=7!%i1'_!t10!%i14!%hP$=nQ!%gt'!%gh'_!%gh'!%g[7!%gO'a!t10!%gO4!%g$$=tQ!%f^'!%fR'a!%fR'!%fE7!%f9'c!t10!%f94!%e|$!%eo-!%ec'c!%ec'!%eV7!%eJ'e!t10!%eJ=!%e>6e!%e>/?g!#85/CfQO2S?hQ!s>2V!s>%i!s>3d!s>%j!s>$!ts$?jO2Q?ip+02MfQQ!%Wa%?hp+01jfQQ!%KZ%!%Wr9!%W_0!%KQ>!%KW0!%KQ8!%Pu0!%KQ_?2!,NJ&>iQ>j!w5&!%KO~!%KO~!%KO~!%KO~!%KO~!%KO^?Nep+029!%KO-v2K!%Ik$v!s+$!%KHC!s+$a!%D7Gb!sLHc!sLHd!sLHe!sLHf!sLHg!sLHh!sLHi!sLH!%J[C!s+$k!sLHl!sLHm!sLH!%JAEw2M!y\%w!u`Ci2x2r!sR%x!s~7!%H[0y2U!%HZ$!-q=$_i2z2V!#8c$z!t8+!zh?!%Kyk{3Hlt!sS${f0O1Q?0g01R=!#Z^$!%$75!%$31f5f0O;!#_R,!#\f&!%#h/1!-/8:!%Ih-2Q!,Ni&S?k!%Ig3?l!%Ig+?l!%Ig+?m!%$k1g01SOS?n!uD$!#jC+9!%HX'T[O2S?!$_R0;!#YO%1AQ26O1O2S?!$H~/6=!sG,12!u=42!s;35fO1!s$<2S?q!%&+&UjS?r!%&++!#_Y,!%&28!%%s/!vu%!v8$O3S?s!%&%2!u{4QQ?oO3S?!+o<,6RQ?pO3S?!$a4-SQ?qO3S?vQ3tQ?r!%&5+!tn/Q!%%/3!%$p/?s!%$p2!t],!tO%!tA%!t3+Q!t31!s}-!%$A-?s!%$A2?nf1!u\0hQ!xL2iQ!x<2jQ!wH&Q?r!%$D&!tD&!%#>,!%##/?s!%##2?nf4!tF0|!tF3}!tF3~!tF/U!%D7-!sw&5!sw/7@!sw27A!sw27B!sw/V!%CY+Q?9f0Q?nf7!sw0S!sw3T!sw3U!sw/Y!%Ak+!sI-d!sk3e!sk3f!sk/Z!%AC&!#kWEf~!%$uC~!%8}K;Q4QO2!t{3v!t{3w!t{/]!%@z&!sG,86!sX287!sX/^!%@R$!#n+H1C!$#zFC!uYL?Q4SO2!tn3F!tn/a!%@B$!sE-S!sE/bfAO3!u3JG!u3GG!u3LCQ4UO2!t[/e!&Dx$!%+z&f!%,8%w!%,8/y!%,8'qQ?wfM!%,8,!+p%$x!%Oz$!%,?1[Q!%,E4!%s$'4HQ!,K502;!s72>v!s73t!s7+!,M}$!,Mo$!,Ma$5k!%st9S?!uH$yO2S?z!#_H3z!#_H+5[Q?y!%-g&xQ!,K0$!vd$!%-fPr!,tr3E!%A7/W6!}/%F!xG,p+01I!%-W%0f:!/LP2!#>+7!}v'GQ?m!%/_/p+01J!-<7+!#>R=!%a30!#>@6{!#>@,{!#>@,|!%0[/!t@2O!%1%$=f0g01XES?}fGQ68!#=eB1Q4O!#=Q8~O3O3!#=:?!uZ'HQ?s!v'4K!v'>!uX$O3S@0!uH4K!uH7Q?}fHQ4QQ!tc1!$i%$!t`7J!t`7M!t`8!tR6M!tR;J!tR/!tD5K!tD7N!tD61!tD7N!tD61Q?}fK!tD,!$d9$!tD1M!tD7P!tD63!tD7P!tD64Q?}fN!tD-!s[3RO3Q1Zg01YN!s?1S!|Q1p!/U{&Q!/Uv$Q1\Q!/Ul81Z\!sp1T!/Uo+Q1pg01[l!sG1U!~w'4Q1yQ49Q1~!#4`$!,Fu$3O1Q24Q1=Q?}fU!uB'S@1!yF$!#3&&!-~j$1?fVf2O2S@!#]G&x!#7,+Uf1O2S@3Q!#]x,!sN+!&CT&@!x~$?Q@1f1O2g01]<!tC'f1f0O5O6f;f6O6i2|2H!/@m$!&zo$;!u1268!u1$!tp+;f1O2Q@!-Us0;g01^IQ1mQ!',e$!s/%5d!s/'e!s/'g!s/'_!s/'`!s/'b!s/'m!s/'n!s/'o!s/'p!s/&4A!s/'E!s/'J!s/'L!s/'NQ1nQ49!-t#8!s$/S@4fTf:fL!s]$!']=$Q@4O3S@5f2f1!v&&1!x5$S@6Q24Q!#ik'@5Q3I!u{$!v^+!#pf$Q!si&!&Fb/!si&!&Fc,5d!s:&!&FD,5e!s:&!'?{-g!s:&!&FF,5_!s:&!&FG,5`!s:&!&FH,5b!s:&!&FI,5m!s:&!&FJ,5n!s:&!&FK,5o!s:&!&FL,5p!s:&!&9r,4A!s:&!&Ep-E!s:&!&Eq-J!s:&!&Er-L!s:&!&Es-N!s:&G!#ux$@HO2S@!s0$JO2S@KO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2S@SO2S@TO2S@UO2S@VO2!#@,+3I!#>H23I!&Cz'_ZS@WQ@8Q@VQ3IQ@8!$%9&}Q49!-N/$p-0f0Q1^p-0f1Q3Ig01`6S@X!s>%3IQ2DQ3Ii2}1pn0112}0003!#Uf%!s#$S@YQ3I!sB$:0003!#V#$}!s'$i2~;bv_unsignedi308bv_is_wfn10112!sn$2012~13!#Vz$9S@ZQ1BQ4Qf0O6Q3IQ>SQ3!&b~$@[i312H5pB2131Q3Iei322H4pB0132Q@VQ@WQ@9Q@U!ud$9!ud&5d!ud<Q!u_'!s-'!ud$!uF'!ub4!sB5!u`'00S@\!u~<!uc>]!uc1@[!uS$2Q3Ie!uM$1Q@U!uM$:Q@T!sH$:!uM'eQ!vI3!sd&1!sd+2Q@T!sd$;Q@S!sH$!#z|&5g!v3M3IQ!xS,!uo4!v3?!v0W^!v0ES!uJ$<Q@R!sH$<!uJ'_!uJQ!s1,!{N$!{F;_!uq~!uq/!x:ER!un$=Q@Q!sH$=!un'`!xx;!vT0Q!sd$>Q@P!sH$>!sd'bQ!zD:!tJ0P!sd$?Q@O!sH$?!sd'm!tJHO!sd$@Q@N!sH$@!sd'n!wxQ\!wQ~!wQQN!uG$AQ@M!sH$!$'X&5o!v,HM!sd$BQ@L!sH$B!sd'p!wQHL!sd$CQ@K!sH$C!#yf&A!tJHK!sd$DQ@J!sH$D!sd'EQ!}1:!tJ0J!sd$EQ@!|C$@E!sd'J!tJHI!sd$FQ@H!sH$F!sd'L!unHH!sd$G!xY%Q@!$-a'N!tJG!s<&0131f!#|a%32!s0+!s:~!s:L4!#z8%!#TSE!s3$|Q@7!#C?'ef0!/b0%|f2f0f1O!&A4$HQ1~Q@6O1e!#OH%!#Ci&3tQ!#Db$O3eg01`[g01ajQ@4Q3CO3O6Q?nf:O1Q5IQ5GQ5KQ5J!#I7+W!#Y>'AQ!%wt$xO2f3Q3x!#DU&x!#A1%`!#?Y&x!wk:2Hi331E!uz$3!t{$`O1eS@a!#Vx0=!#Vx+!uz$!/$[23b!/,v$Q1vQ4V!-I:&@bO2S@c!-E>a!/#3C!-~^C!/Mw&!/1~$4VO2O3Q35!/$B-!-A`F!-~X$3h!ua&3g!ua,O!-A]/Q!-~:+!yR,!#t`>212IQ@c!xP&:U!#NX-?q!#NX&!-2-$?Q4UO2f5Q4U!#Fg&U!x\&!$HU'U!~/:!#sb$!xW&d!zT$!-O@06<!#`e&!z'+Z!%|N$@eQ4j!s<,{!%z4$4jfgQ@efE!-aE2!-a7-3xQ4HO3S@f!s@$l!s+$m!s+$q!s+$!-`/,>vQ!-^W0>t!s7%!-^L&S@gO2S@hO2S@iO2S@jO2S@kO2S@l!#HZ2@l!#_|&8Q3bQ@bQ@l!s/&!-^L$@kQ4gQ@fQ@j!s8$lQ@i!s/$mQ@h!-^:%@gQ!-^/-!v_$!~I$32f5!~j&!$@{MH!#`g,>{f6Q4H!x5'H!x5&m!x5'H!x5Gm!x54@!-_16[!&$a$@nQ4}!s<,|!%}-$4}fdQ@nfF!-_&2!-^t-3xQ2;O3S@oQ28Q!-^z$!-^l$!-]z$!-]l->vQ!-\<0>t!s7%!-\1$S@pO2S@qO2S@rO2S@sO2S@tO2S@uO2S@v!x84v!x84v!x8-~Q@u!x8$oQ@tQ!-\:$@s!s/$1Q@r!s/$5Q@q!-[w%@pQ!-[l0!xC06!xCT2;!xC/|f7Q2;!un&2;!xC&!$:X&2;!#70;!xC-w!xC4A!&D-,!x,+\Q>!vS$x!#37->!/yv'S@y!sR,}!&6w$@yfuQ@xfG!|h$!'ad6>tO3S@z!xg0!s:%!'w8-<!s:&!'ps,4>!s:&!'w80!s:%!'w80!s:$A0!yG0!s:%1!yJ0!s:%!'w8-W!s:$!s7-Y!s73[!s73]!s7%!#lE+SA3O2SA4O2SA5O2SA6O2SA7O2SA8O2SA9O2SA:O2SA;!zG3A;!zG3A;!zG,@zQA:!s/${QA9!s/$|QA8!s/$}QA7!s/$~QA6Q4gQA0QA5!s/$1QA4Q4hQA2QA3!'`w%>tO2!#\U2!ze07!zeT>t!#mk-?fB!t3$f8Q>t!w8,!zl$A!#O:&>t!zlFA<!zl4BQ>n!&=|&!z@+]Q>vO2SA=!zl0r!zl+A>!sR,~!&:k$A>frQA=fHQ>v!zl:vO3SA?!zl1!s:$@!zl1!s:$A!zl1!s:$B!zl1!s:$C!zl1!s:$D!zl1!s:$E!zl1v!z60W!s73Y!s73[!s73!vA$!'8?1AFO2SAGO2SAHO2SAIO2SAJO2SAKO2SALO2SA!'v73AM!zf4M!zf,A?QAL!s/$@QAK!s/$AQAJ!s/$BQAI!s/$CQAH!s/$DQAG!z]$EQAF!z]'v!z]3!z[08!z[Uv!z[1C!t1$f!s?$!w;+!z[%N!z['vQ!#VoV@_Q!#\7>AO!#RD~!#RDA!|e0N!|e4CQ>q!&Ci%g01c5!#ol$>!#xK%!&8b-=f<f8f7!$7S&Dp,1aQ1vf9f6f5g01dG!#n:0a!#n:'g01eU!sC;f4f3f2f1f0fbOH!#v?=EQ?|f?!#tK55N!s=,!$%1-!&9H8?!&,pBE!&9CMFQ@0f@!tb7S!s=,!tb0!&6P7@!tbCF!&9@1!%8`$!#y\7@0fB!t_9B!t_MB!t_CH!&81<IQ@0fC!#wu55S!s=,!tQ/!&8-8C!tQCI!&8-%?A!#x<3KQ@0fE!#x&55S!s=,!u|0!&6w7F!tQCL!&6wHG!snCMf5O3Q!%2=,!&5k8I!snCP!&5k0Q!$/Y$AP!$/Y/k!#UA'UQAPfGQ3xQ!#TK%!&5k3!&5M>!#8T&?<!s/'=!#7W/F!#7WM!&5S/p+01o!#uQ$g!v-$ZfL!#}R3oO3!#|y%ZfL!#|j3oO3SAQO!&5\&AQO2O3p+01nf0!&5_D!-eT4!&'h'!-eX1!&5_9p+020!&5b8!sA%!&5e7!sA%!&5h7!sA&2!sA25!sA,!&5n6!sA&!&5q6!sA&!&5t6!sA&!&5w6!sA&!&5z6!sA&!&5}6!sA&!&6$6!sA&!&6'6!sA&!&6-rN!xJ=!&`]1!&6-9p!%6T$!&14921!&14;21!&14;21!&14;21!&$V4P!sA,!%Iz16Q!sA,!%D+16R!sA,!%>p16S!sA,!%:A2TQ!%:41UQ!%:#1VQ!%9r1WQ?F!&6,N!$>nG23!%-OF3!$>nC!&7<:P!y-=P!y-2!&7<;23!y-=3!y-=3!y-=3!y-=3!y-=3!y-=3!y-=3!y-=3!y-7!sA+!&<T6!sA&!&<W6!sA&!&<Z6!sA&!&<]%!&84ZQ!#?b4!x9'Q!x92!&84;24!&84;24!&84;24!&84;24!&84;24!x95g!sA,!x93h!sA,!x93i!sA,!x93j!sA,!x93kQ!%AN06m!sR,!x/3o!sA,!x/3q!sA,!x/&!-HVdp+027!~WG7!~WC!y>1AQ5SfS!#DO4!y>'S!y>2!&:1;27!&:1;27!&:1;27!&:1;27!&:1;27!y>5{!sA,!y>3|!sA,!y>3}!sA,!y>3~!sA,!y>270!sA,!~Q271!sA,!%Fn23!sA,!%Cu25!sA,!yH%!&:w`28!&:w;28!&:w;28!&:w;28!&:w;28!&/i4?!sA,!wR27!%Gu,!wR27A!sA,!wR27B!sA,!wR3C!sA,!wR3DQ!%H|1F!sR,!wH3H!sA,!wH&J!wFA!}hH;!}hG;!}hC!&<j<2;!&<j;2;!&<j;2;!&<j;2;!&<j;2;!xW5R!sA,!xW3S!sA,!xW3T!sA,!xW3U!sA,!xW3V!sA,!xW3W!sA,!}'3X!sA,!xa3Z!sA,!xa&!&=NW2<!&=N;2<!&=N;2<!&=N;2<!&=N;2<!wJ5c!sA,!wJ3d!sA,!wJ3e!sA,!wJ3f!sA,!wJ3g!sA,!wJ3h!sA,!wJ3iQ!%PE1k!sR,!w@&!-A~`p+02?!|yG?!|yD!&?752?!&?7;2?!&?7;2?!&?7;2?!&?7;2?!xO5t!sA,!xO3u!sA,!xO3v!sA,!xO3w!sA,!xO3x!sA,!xO3y!sA,!xO3z!sA,!|s3{!sA,!xY&!&?iO2@!&?i;2@!&?i;2@!&?i;2@!&?i;2!,iC4!&?i&2@!&-A45!sA,!wB2!&?i&2@!wB487!sA,!wB288!sA,!wB289!sA,!wB28:!sA,!wB28;Q?J!&@9@!|i>?K!|P8!$jcI!&A/&2B!&A/;2C!&A/;2C!&A/;2C!&A/;2C!x-5C!sA,!x-3D!sA,!x-3E!sA,!x-3F!sA,!x-3G!sA,!x-3H!sA,!x-3I!sA,!x-3J!sA,!|J%!&AWN2D!&AW;2D!&AW;2D!&AW;2D!v}5P!sA,!v}3Q!sA,!v}3R!sA,!v}3S!sA,!v}3T!sA,!v}3U!sA,!v}3V!sA,!v}3W!sA,!v}&!-<o\p+02!$q~F2!$q~I!&C6&2F!&C6;2G!&C6;2G!&C6;2G!x45]!sA,!x43^!sA,!x43_!sA,!x43`!sA,!x43a!sA,!x43b!sA,!x43c!sA,!x43d!sA,!x4&!&CTK2H!&CT;2H!&CT;2H!v`5i!sA,!v`3j!sA,!v`3k!sA,!v`3l!sA,!v`3m!sA,!v`3n!sA,!v`3o!sA,!v`3p!sA,!v`&!-:lZp+02K!{lGK!{lJ!#Ag&J!&E%;2K!&E%;2K!wo5u!sA,!wo3v!sA,!wo3w!sA,!wo3x!sA,!wo3y!sA,!wo3z!sA,!wo3{!sA,!wo3|!sA,!wo&!&E=I2L!&E=;2L!&<H41!sA,!&5p22!sA,!vC2!&E=&2!,jF4!&E=&2L!vC4!&E=&2L!vC4!&E=&2L!vC497!sA,!vC298!sA,!vC%!-8wYp+02O!{2GO!{2I!&F`&2N!&F`;2O!wR5<!sA,!wR3=!sA,!wR3>!sA,!wR3?!sA,!wR3!%_5'!wR5A!sA,!wR3B!sA,!wR3C!sA,!wR&!&FjG2P!u~5F!sA,!u~3G!sA,!u~3H!sA,!u~3I!sA,!u~3J!sA,!u~3K!sA,!u~3L!sA,!u~3M!sA,!u~&NO!zPYS!zPGS!zPJ!#CD&!&^84!&H'&2S!w55S!sA,!w53U!sA,!w53W!sA,!w53Y!sA,!w53[!sA,!w53]!sA,!w53_!sA,!w5&!&H'E2T!ua5d!sA,!ua3f!sA,!ua3h!sA,!ua3j!sA,!ua3l!sA,!ua3n!sA,!ua3p!sA,!ua&!&H'W2W!ynGW!ynJ!#<n&!&]r4!&H$&2W!vp5w!sA,!vp3y!sA,!vp3{!sA,!vp3}!sA,!vp2!&H$&2W!vp4!&H$&2W!vp'!&H$D2X!uD4!&H$&2X!uD4!&H$&2X!uD4!&H$&2X!uD4!&H$&2!,p&4!&H$&2X!uD5A!sA,!uD&!&H$U2[!y4G[!y4I!&G}&2!&]@4!&G}&2[!vS5H!sA,!vS3J!sA,!vS3L!sA,!vS3N!sA,!vS3P!sA,!vS&!&G}A2\!u#5U!sA,!u#3W!sA,!u#3Y!sA,!u#3[!sA,!u#3]!sA,!u#&!&G}S2_!xRG_!xRJ!#OL&!&\R4!&Gz&2_!v65d!sA,!v63f!sA,!v63h!sA,!v63j!sA,!v6&!&Gz?2!/O;4!&Gz&2`!tb5q!sA,!tb3s!sA,!tb3u!sA,!tb&!&GzRc!wpGc!wpJ!#6Y&!&[P4!&Gz'c!uq4!&Gw'c!uq4!&Gt'c!uq4!&Gq'c!uq+!&Gn>!/Dp4!&Gn'd!tE5p!sA,!tE3r!sA,!tE%!&GnQg!w6Gg!w6I!&Gn'!&Y24!&Gk'g!uT4!&Gk'g!uT4!&Gk'g!uT+!&Gk<!/:k4!&Gk'h!t$5I!sA,!t$&!&GkNk!vTGk!vTJ!#K`&!&Vl4!&Gh'k!u75[!sA,!u7&!&Gh:!/0l4!&Gh'l!sc+!&GhLo!urGo!urJ!#;@&!&TN4!&Ge'o!tr+!&Ge730!sF+!&GeI3!$>bF33!u8J!#<Y%3!&R#+!&GbI36!tUG6!tU>!&GbA3!&S&3!&G_535!-&Z9R!&G_634!sy2SA!&EN'!-&Z/R!sG,S!tB&!&G_+34fqO2SAT!-&B,R!&G_$AUO2SAV!&G_'A!&FU-2f!&G_%n!t+,WQASp+02b!sW'W!#P`0!&G_$!sW-X!sW&O!sW'X!sW/2Q?!sW3Y!sW%1n!sW'Y!sW-1XQ@0!ug2Z!sW&T!sW'Z!sW/!-'x&!sW+QAS!&Hi+!&Hm,AV!$T;%!&HmC!sr$!&Hm3A[O2O2SA\!&Hm1A[!&HmF1S!&HmKA\!&Hm'j!t\%+01OO2!&Hm6ATQAUQ!&Hm?37!&HmH3!,#T0!&HmN39!&HmH3!+|^/!wI'!&Hm43;!&Hm;3:!&Hm,38!&HmV3;!&HmH3=!t|6!&Hm53=!&Hm0A!,[D0`!&H;$A^Q!s?12:!s?&_!s?3[!s?&`!s?3n!s?&a!s?23!&I`%Ab!s?$!y\%bO2QAap+02e!&H~/!,lr>!$\K&<>!s/'@p!$\K,p+01U!$\NM<A!$\N$A`p!#}t$!tU/!,hm=!tU+G!s/'H!tU`I!tU&_p!&u\$!,n<6!,n-4!,sB$<!$zz0!,kr0>t!s7%!,q3-SAcO2SAdO2SAeO2SAf!$r13f!$r13f!$r1+;xQAeQ!&M0$Ad!&M0%Ac!,k`'!v$_!&MB+!$qX'A^p!'7T$<Q!$va'!$qT$g!|&1!$qT7!$pr+!$p=mg!$p=&!&Pz3!&PY>!$dG'[!s/'\!vI_!&PW+!,nx1!,nZ>!zw+!$wI&!,n^$!zw\O!tR$!&Q{M3=!&Q{H3?!#525!&Q{53?!&Q{0Ah!#52/b!&QI$AiQ!s?12<!s?&j!s?3]!s?&k!s?230!s?&l!s?3!&Rn%Am!s?$!#52$mO2QAlp!#L8$!&R1,!,e#>!wb+q!s/'s!wb3W!wbOt!|N&kp!$+E$!tU/!,`i=!tU+{!s/'|!tU`}!tU&jp+01g!,f;8!,f,4!,kR$!,kD->v!,cq1>t!s7%!,iC+SAnO2SAoO2SApO2SAqO2SAr!#553r!#553r!#55+<[QAq!s/$vQA!,iU&A!,iU&An!,c_,!v6_!&VP+!#5@+ip!'D_$>!#5@&>!#5@%s!|8,!%/KEs!#4M&!&YK6!&Y&>!#4P'd!s/'e!uY_!&Xu+!,f/1!,ef>!tR'=3!s/'4!tR_=5!#4P$!&ZAL3?!&ZAH3!,8_0!&ZAN3A!&ZAH3!,7I0!&ZAN3C!&ZAH3!,6Z0!&ZAN3E!&ZAH3!&ju0!&ZAN3G!&ZAH3!&ju/!&ZAO3I!&ZAH3!&j&/!&ZAO3K!&ZAH3!&f7/!&ZAO3M!&ZAH3!&b60!&ZAN3O!&ZAH3Q!t10!&ZAN3Q!&ZAH3!&b60!&ZAN3S!&ZAH3!&b60!&ZAN3U!&ZAH3!&b60!&ZA7!,B71UfRO2!sd+R!t4%n!%hP&!#F=$!&VN9!sFC1!sF31!sF~!sF~!sF~!sF~!sFo!s+$]QATep+01O!&Vn,342K!yw$3!&Oj$!&Vn~!&Vn~!&Vn~!&Vn~!&Vn~!&Vn~!&Vn0352M!y\%5!u`Ci362r!sR%6!s~7!&U</373W2'pB2137i382K5!s_$8i392V!s2%9!t?+!+z8:3:2M!sR%:!tkE;2r!sR%;!tkE<3UB9!tk$<i3=3UB8!s3$=i3>3UB7!s3$>i3?3UB6!s3$?i3@3UB!&#k$@i3A3UB4!s3$Ai3B3UB3!s3$Bi3C3UB2!s3$Ci3D3UB1!s3$Di3E4HCK!s[%Ei3F2G!s2%Fi3G4Hfm!vK%Gi3H4HMr!s4%Hi3I4HMi!s4%!1e8$Ui3J3E!&[?$3J!ut$w!zcH!&[kC!s+$!&[e&3K3T!,,n$3K!woEL3T!,,n$3L!wpEM3T!,,n$3M!z^EN4HC!,1W$3N!{ZH!&]>j3O3Hg!#MI$O!#<T/1!#7L-i3P1o!wd$P!s^$p!t+$qi3Q3T1!v0%Q!t9+!v]<R3T1!v0%R!v0ES3T!,,H$3S!sSET3T1!v\%T!sSEU3T1!yn%U!w1Hs!w1H!,+XC!sL$Y!w&+12R!w&%!1lJ0!s+$ui3V3S1!|b%Vi3W3S1!sl$3Wi3X2K!vc%Xi3Y2S!wD%Y!z{EZ2M!s^%Z!zzE[2r!sR%!yWF\2EB!tj$\i3]3Hfm!s3$]!sE$2i3^3HMi!s9$^i3_1M!s1$_!t7$3i3`3R!y%&`i3a3R!xa&ai3b2R!uQ%bi3c2R!sK%ci3d4reg!#\T$do").
Qed.
End RUNZ.

Theorem u6_adler32_z : U6_adler32_z_stmt.
Proof.
  unfold U6_adler32_z_stmt.
  intros regs m rom retw usp a adr len R1 Hret R2 R10 R11 R12 Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd.
  change (2 ^ 64) with two64 in Ha, Hnw, Husp.
  exact (uadler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd regs R1 R2 R10 R11 R12).
Qed.

(* [comment removed for export] *)
Theorem u6_adler32_z_null : U6_adler32_z_null_stmt.
Proof.
  unfold U6_adler32_z_null_stmt.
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

(* [comment removed for export] *)
Theorem u6_adler32 : U6_adler32_stmt.
Proof.
  unfold U6_adler32_stmt.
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
  destruct (u6_adler32_z r1 m rom retw usp a adr len S1 Hret S2 S10 S11 S12 Ha Hadr ltac:(lia) Hnw Husp Hstk Hbelow Himg Hrd)
    as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split; [| exact F2].
  eapply keeps_cs_trans; [exact K1 | exact K2].
Qed.

Theorem u6_adler32_null : U6_adler32_null_stmt.
Proof.
  unfold U6_adler32_null_stmt.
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
  destruct (u6_adler32_z_null r1 m rom retw usp S1 Hret S2 S11 S12 Husp Hstk) as (r2 & m' & M2 & V10 & K2 & F2).
  exists r2, m'. split; [eapply msteps_trans; [exact M1 | exact M2]|]. split; [exact V10|]. split.
  - eapply keeps_cs_trans; [exact K1 | exact K2].
  - exact F2.
Qed.
End FXG.
