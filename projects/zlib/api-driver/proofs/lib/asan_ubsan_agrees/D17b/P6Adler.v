(*                    (P callee kits,          ): S6Adler carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                      (tablify value mode against        's AddrEP.v, then the dcache fact rename). *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Frame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SumWalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzZ. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzCk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzMem. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6Adler_code. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import FuzzAdlerLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6AdlerB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel CkMathAdler CkWalk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P6Adler () := KReplay.lz_vm "##h7C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init5Logic2eq00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8PropExec4getrK!tRD!ug>1Z!u`/!tp-4True01C!t'@4BvWf!sIA7Z_to_bvC56Stdlib6ZArith6BinInt1Z6eq_dec!vE26Specif7sumbool!ve/!u960C!u973not!wD:x!w^49Datatypes6option!x$:3and00I!x%[6CatSim6msteps00C:!soZ5WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!z0fmkstC9!smZ3cks7CkModel?adler32_z_model!tj\7FuzzMem8bytes_at!z%=to_nat!t8\<RefMemcpyLib8keeps_c!vs]5Frame9frame_modK!zP;4list02!zp<4prod00K!sFA1!v6<3sub!tKB1!|p88eq_ind_r!t%<2le!#4'?!tc=2l!x7=3add!~89or!~8>!uA%!#6ve3rdn!vO<3nat!#6S3!sE21K!#4+B1!|s\4D17b8P6AdlerA6a1_runI4!vi&9micromega:ZM!s1';!v~%!t4$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!xX=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!#=y72eq01!va=!#<f$K!sFA1!tZA=!tZ0C!yQ<4find!#8Pc7byte_at!ud:x!},4!#=i,1!#7ma>!#7m'_refl!#=n[!}t$7!}t&3FXG2M1!ssm6M1_img!#3b`;!sw&Base6img_ok!tpm;M1_readable!s|m8M1_bytes!#52?2!#4lE8!sJF5!#33D2!#33H5!#8vC2!|c6;ZifyClasses;rew_iff_re!#HR=of_n!#Ao=3pow!sC=max!tSB5mkrel!#?%8!tj%fl!siB6mkapp!udC3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#=Y?0!t6?@!vo%_!#EG$_eq!v\<8max_spec!sH<>pow_pos_nonneg!#A-7!#Nl$0!sj<:pow!sf9!uL,:comparison!sp>7!sL%eK!#8F?!#?7/!{RE5Psatz06!sOK2!tLN1!~Q@3!~,F6!}bI1!sqF3!~xE!sIF7!z}B8or_morph!t`F7!t=E4!z185False00C;!#7Kj3RUN7pro_run!#Pqg4lo16!spihi16!#@-`Lib6lkeeps!#:ul4LPRO!#JGhB8body!wA`!sv12KP!#8?77and_ind!sC86or_i!#F,:or!#EE,5Lists4List2In!sW<2!w3oEPI!{Tq9epi_short!s~q8epi_longC!#]>a<!#]>$_trans!#Y-h<callee_save!xs:!#VT$!#D+pframe".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque adler32_z_model lo16 hi16 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition W8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition M1 (m : word -> option byte) (usp : Z) (s0v s1v s2v : word) : word -> option byte :=
  wbytes (wbytes (wbytes m (Z_to_bv 64 (usp - 8)) (W8 s0v)) (Z_to_bv 64 (usp - 16)) (W8 s1v))
         (Z_to_bv 64 (usp - 24)) (W8 s2v).

Lemma lenW8' : forall v, length (W8 v) = 8%nat.
Proof. intros. apply lenW8. Qed.

Section FRAME.
  Variables (m : word -> option byte) (usp : Z) (s0v s1v s2v : word).
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Himg : img_ok m.

  #[local] Abbreviation MM := (M1 m usp s0v s1v s2v).

  Lemma stk_slot : forall m' z, mem_grows m m' -> usp - 32 <= z -> z + 8 <= usp ->
    store_ok RSEGS m' (Z_to_bv 64 z) 8 = true.
  Proof.
    intros m' z Hg Hlo Hhi. eapply store_ok_mono; [exact Hg|].
    eapply (store_ok_sub RSEGS m (Z_to_bv 64 (usp - 32)) _ 32 8);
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
  Lemma M1_bytes : forall adr n, 0 <= adr -> adr + Z.of_nat n <= 2 ^ 64 -> (adr + Z.of_nat n <= usp - 32 \/ usp <= adr) ->
    bytes_at RSEGS MM adr n = bytes_at RSEGS m adr n.
  Proof.
    intros adr n Ha Hn2 Hn. unfold M1.
    rewrite !bytes_at_wbytes; rewrite ?lenW8', ?u64_lit by lia; try (change (Z.of_nat 8) with 8); try lia.
    reflexivity.
  Qed.

  Lemma M1_readable : forall adr len,
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b]) ->
    (forall i, 0 <= i < len -> exists b : byte, rdn RSEGS MM (Z_to_bv 64 (adr + i)) 1 = Some [b]).
  Proof.
    intros adr len H i Hi. destruct (H i Hi) as [b Hb]. unfold M1.
    edestruct (rdn1_wbytes RSEGS) as [b1 Hb1]; [exact Hb|].
    edestruct (rdn1_wbytes RSEGS) as [b2 Hb2]; [exact Hb1|].
    edestruct (rdn1_wbytes RSEGS) as [b3 Hb3]; [exact Hb2|].
    exists b3. exact Hb3.
  Qed.

  (* [comment removed for export] *)
  Lemma M1_rd_s0 : rdn RSEGS MM (Z_to_bv 64 (usp - 8)) 8 = Some (W8 s0v).
  Proof.
    unfold M1. rewrite !rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s1 : rdn RSEGS MM (Z_to_bv 64 (usp - 16)) 8 = Some (W8 s1v).
  Proof.
    unfold M1. rewrite rdn_wbytes_out_Z by (rewrite ?lenW8'; change (Z.of_nat 8) with 8; lia).
    apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia.
  Qed.
  Lemma M1_rd_s2 : rdn RSEGS MM (Z_to_bv 64 (usp - 24)) 8 = Some (W8 s2v).
  Proof. unfold M1. apply rdn_wbytes_hit8. rewrite u64_lit by lia. lia. Qed.
End FRAME.

(* [comment removed for export] *)
Definition LPRO : list reg := [1; 3; 4; 5; 6; 7; 8; 9; 11; 12; 15; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.
Definition LEPI : list reg := [1; 3; 4; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

Section RUN.
  Variables (m rom : word -> option byte) (retw : word) (usp a adr len : Z).
  Hypothesis Hret : ret_ok retw.
  Hypothesis Ha : 0 <= a < two64.
  Hypothesis Hadr : 1 <= adr.
  Hypothesis Hlen : 0 <= len.
  Hypothesis Hnw : adr + len < two64.
  Hypothesis Husp : 32 <= usp < two64.
  Hypothesis Hstk : store_ok RSEGS m (Z_to_bv 64 (usp - 32)) 32 = true.
  Hypothesis Hbelow : 1 <= len -> adr + len <= usp - 32 \/ usp <= adr.
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS m (Z_to_bv 64 (adr + i)) 1 = Some [b].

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
  Lemma pro_run : forall regs,
    getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len -> len <> 1 ->
    exists r, msteps RSEGS (mkst regs ((waddr! AddrP.f_adler32_z) : word) m rom)
                           (mkst r ((waddr! (AddrP.f_adler32_z + 0x78)) : word) (M1 m usp (getr regs 8) (getr regs 9) (getr regs 18)) rom)
      /\ getr r 2 = Z_to_bv 64 (usp - 32) /\ getr r 11 = Z_to_bv 64 adr /\ getr r 12 = Z_to_bv 64 len
      /\ getr r 14 = Z_to_bv 64 (lo16 a) /\ getr r 13 = Z_to_bv 64 (hi16 a)
      /\ lkeeps LPRO regs r.
  Proof.
    intros regs R2 R10 R11 R12 H1.
    eexists. split.
    - stepz F_adler32_z_x0 D_adler32_z_x0. rewrite (hi16_machine a) by lia.
      stepz F_adler32_z_x4 D_adler32_z_x4.
      stepz F_adler32_z_x8 D_adler32_z_x8.
      stepi F_adler32_z_xc D_adler32_z_xc; znorm. rewrite (zv_srli_mod (a * 2 ^ 48) 48), (lo16_machine a) by lia.
      stepb_tk F_adler32_z_x10 D_adler32_z_x10 ltac:(condZ).
      stepb_ft F_adler32_z_x64 D_adler32_z_x64 ltac:(condZ).
      stepz F_adler32_z_x68 D_adler32_z_x68.
      sd_z F_adler32_z_x6c D_adler32_z_x6c (usp - 8) ltac:(apply (stk_slot m usp Husp Hstk); [apply mem_grows_refl | lia | lia]).
      sd_z F_adler32_z_x70 D_adler32_z_x70 (usp - 16) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, mem_grows_refl | lia | lia]).
      sd_z F_adler32_z_x74 D_adler32_z_x74 (usp - 24) ltac:(apply (stk_slot m usp Husp Hstk); [apply grows_w, grows_w, mem_grows_refl | lia | lia]).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Lemma epi_short : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0xf0)) : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_adler32_z_xf0 D_adler32_z_xf0 s0v (usp - 8) E0.
      ld_z F_adler32_z_xf4 D_adler32_z_xf4 s1v (usp - 16) E1.
      ld_z F_adler32_z_xf8 D_adler32_z_xf8 s2v (usp - 24) E2.
      stepz F_adler32_z_xfc D_adler32_z_xfc.
      stepret F_adler32_z_x100 D_adler32_z_x100 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  Lemma epi_long : forall regs s0v s1v s2v,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 (usp - 32) ->
    exists r, msteps RSEGS (mkst regs ((waddr! (AddrP.f_adler32_z + 0x3b0)) : word) (M1 m usp s0v s1v s2v) rom)
                           (mkst r retw (M1 m usp s0v s1v s2v) rom)
      /\ getr r 2 = Z_to_bv 64 usp /\ getr r 8 = s0v /\ getr r 9 = s1v /\ getr r 18 = s2v
      /\ lkeeps LEPI regs r.
  Proof.
    intros regs s0v s1v s2v R1 R2.
    pose proof (M1_rd_s0 m usp s0v s1v s2v Husp) as E0.
    pose proof (M1_rd_s1 m usp s0v s1v s2v Husp) as E1.
    pose proof (M1_rd_s2 m usp s0v s1v s2v Husp) as E2.
    eexists. split.
    - ld_z F_adler32_z_x3b0 D_adler32_z_x3b0 s0v (usp - 8) E0.
      ld_z F_adler32_z_x3b4 D_adler32_z_x3b4 s1v (usp - 16) E1.
      ld_z F_adler32_z_x3b8 D_adler32_z_x3b8 s2v (usp - 24) E2.
      stepz F_adler32_z_x3bc D_adler32_z_x3bc.
      stepret F_adler32_z_x3c0 D_adler32_z_x3c0 retw ltac:(rwR; reflexivity).
      apply mst_refl.
    - post.
  Qed.

  (* [comment removed for export] *)
  Theorem adler32_z_run : forall regs,
    getr regs 1 = retw -> getr regs 2 = Z_to_bv 64 usp -> getr regs 10 = Z_to_bv 64 a ->
    getr regs 11 = Z_to_bv 64 adr -> getr regs 12 = Z_to_bv 64 len ->
    exists r m',
      msteps RSEGS (mkst regs ((waddr! AddrP.f_adler32_z) : word) m rom) (mkst r retw m' rom)
      /\ getr r 10 = Z_to_bv 64 (adler32_z_model a (bytes_at RSEGS m adr (Z.to_nat len)))
      /\ keeps_cs regs r
      /\ frame_mod m m' [(Z_to_bv 64 (usp - 32), 32%Z)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_P6Adler ()) [] "#,r5p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>g003LS1?Q1=g003fS1@f0g004mS1AQ!t8$5PS1B!s{$g005nS1Cg006JS1DQ15Q!sA&O2dO3S1EO2p,4retwO3Q!s|$Q1@f1Q!sr$!sR$!tm,FQ1CQ!sk&F!sf&GO2g006mS1HQ1<p,3uspO2S1I!su/2!su1!v1$JO1S1K!sx-K!sx&LO2Q!ss&1aO2!sn/3!sn-1!sn&MO1S1N!sn-N!sn&O!sn,3adrO2S1P!ss/4!tc12!sy$!u`&QO1S1RO1S1S!t$-S!t$&T!t$-lenO2S1UO3g007SS1V!s;%!w,,g0083S1WQ1?g008SS1X!sI23S1Yg0091S1ZQ1YO1S1[O2Q1WQ1YQ1[g009JS1\Q1>!s%$\!xi%9dS1]Q!yi&8!u-%^O1pB1000S1_Q1_g00:FS1`g00:aS1ag00;jS1bg00=XS1cp,2fxf9!v#$<!v#-!v,+1!s84!sD2!vN&dO1S1eO1S1f!s7%gO1S1hO1S1iO1!s$3S1jQ1CO3S1kp,1mp,3romO5Q!t_'1!zP&f0!sA'S1lO3Q1`!z`6K!sq&mO2S1n!w^%g00>_S1op,!uj$@4S1pQ1b!t;&adrg00A>S1q!x/&1O4S1rO2O2S1sO3S1tQ!vS$A^S1uf9f!x4%BmS1vp,1m!|~$D6S1wg00DV!t`$XO2S1xg00E6!s6%!tX+EVS1y!|#%!w%$!~4$zO2S1{O2S1|Q1zO4g00F3S1}Q1x!y#%~O3S20O2O2O2i202m'pB0120O2i211r!s3$1O2f0Q!yR$FSS21!tD$!yj%Q1Xg00G1S22g00GMS23f0O2S24g00GkS25g00HGS26!v/%f1O2!xo4!s%~!s%j;!ys5!s$~!s$+S27O2S28Q22!w7'f2!y:$HdS29Q22Q!vw+3O2Q1{O2Q22!xs%!#4='2:O2!}d&2;!x&$`Q24Q25f0f4O2O2!~I$^!s%$?Q1]g00I>S2<Q1^O1S2=O1S2>g00I^S2?!{E&!z4%!tL,!yV$S2@g00JdS2Ag00KCS2BO1!z2$KbQ2=Q1wQ1^f0Q1}!t%$O3O2S2CO3i221b!z$$!sk$D!t{%i231ipB1123S2E!}H,=!}H'S!}H%2FO2S2G!t`%f4O2S2HO3Q!#4v/_!s%$`Q1aQ1b!~^+@Q!~w1S2IQ1lO3S2J!~b-!~J&Q!~E%Q!~@2Q1qf7!~7$2K!|T$!#3E$uf@!{Q$2!{s$LO2O2!|f'!|a'i243R12!uX$4i253Hrd!s3$5i266Hbelow!s6$6i273Hn!s3%7i284Hlen!s4$8i293!s3$01!x~&3!#8`+Q25!wh+!s<,S2MQ27!y?$!}|,!sC,NQ!so&M!ye&!yT+!yQ1!sZ,O2Q!wz'!wu%!wr,<Q!wd%O!vb'!sZ+3g00LD!wN$!wI,!ty1f1f=!#7H%p,1ap,4Hretf<f:f9f0p,2Ha!s'$!tc$2Q23!#=_$S2PQ25!wr$!|M%QO2S2R!sL$PQ2QQ2Nf0!s1&1}g00MRS2SO1Q2<Q2SO1g00N>S2TQ1X!s3%\S2U!s3'O:S2Vg00O^S2W!s;'PIS2Xg00PhS2YQ2Yg00QHS2Zg00QhS2[!#5{$RSS2\!#69,O2S2]g00S6S2^Q2]!|7$S]S2_O7g00T=Q!t0&Q2ZO2S2`g00T_f0f2g00UQS2ag00UkS2bg00VKS2cO2Q1?Q!s6%kf0f!w`$cO3dg00WWQ1XQ23f1O3O4S2di2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<!vT$i2=7__arith!s<$=i2>2H0!z<$>i2?1H!s1$?f1f0O2n20110!s#$12!s/&i2@2a0!sc$@O@!}[-!}R3>!#>k&j!#AO&<Q1jO2dO3Q1=eS2e!#=i70!yG,!~5-f!#=k10Q!#D++!~6+w!wm%X6!~>0O3Q1}!wM$O3!#5:$gO3Q1uf>f!#;|%!~-'!uC>?!#3o1Q!t`7mO2Q2gO3S2hQ1uf?!t-1!#4~FA!#4~3iQ!#@_1!#4{C!z\+1O4!uf%jO3S2k!#5+%A!#5+'!#5%6f0!uu02i!u_+!uJ%A!uJ'!u25BQ!#C'A!sC/!uI2!wY'Bf1!#:m'!vIBE!t=4!vF&!u`+E!u`D!sw0D!wB4l!sB+3!u9C@f4!xn$S2m!uC+E!#=2&!sL-5!sL&!ui,Ff5!ugII!ugDI!ugD!tU'7!zk,!s_%8O2g00Y?S2o!tWDL!tW7S2p!tZ0L!#<',q!t]5f9Q2o!t/;K!y`;:!#Ie3!wK2:!uN&j!s>&ufKf:!v24p,1mg00YYS2r!tI2J!tI;9!xpE9!xJ&s!tN$S2t!tQ&Jf9O2S2uQ!#J2$p,1mQ!#I+$vO2S2wO2f5Q2rQ2tQ2wQ21Q1=Q2g!s{$?Q1=f0!sv$!u1$2Q2a!s?$!~a?2AQ!#C=$!}`&2sf1O6!t0$uQ2vf0g00Z4!tU'2O4!s$'i2A1K!t6$Ai2B1V!s1$B!#8Y&10100001!#8Y+!#8y$i2C1M!s1$C!sQ+1!sQ9!xj&!sL$i2D1x!#9W'!sQ$12D000i2E1epB212E!sV$4!s+$5!s+$6!s+$7!s+$8!#NQ$f0p,!#B,$,3Hnwp,!#BW&,3Hrdf3O;i2F2H1!sZ$Ff0O1!#S/$[BS2!#@G&uspQ1@f8!#U>,8O1S2y!#U%+2y!#U%$2zO2!sR31Q17O1S2{O1S2|!sZ-|!sZ&}!sZ52Q2{!#J?$~!sW-~!sW%30O2O5!#TE$\O!ts19Q2zO2S31!s3&}O2S3!t,$9Q30O2S33p,4Huspp,4Hstkp,4HimgO8g00]`Q!uk031Q32Q33O5O1g00_1!t:1:Q!ue':Q!u;':!t4$!z%%!wH%!w0%O8!#E40!#X@&!#Kc12>Q2?Q1bQ!wC3=!t:+=!t:+=!t:$O5S34Q2@!{?,Q2C!{w'!#FY&!#F6&!#YK&23O!#Xf$?Q!#Y<'23O3S35Q1ZQ35O1S36!sJ%35Q36!tk$<!#C5$!|`$f4!#<A'!#US+Q1rO3f0Q35!}_$XQ23!s+$4Q28Q2;Q!#LU-CQ2FO2Q!#L:$Z!tX%f!#_<+3S37O1!#O417!vOMH!yd&!zd$O3S38!vS%!s>+|!s>&9!s>2~!s>&:!y{$!vvJ!v;3=!#MS1Q2KO3i2G4HrdM!s[$G!s+$F!#M4$!#M,$!#L{$!#Lt$!#Ll$!t;$!#Le&!wz$!#L`-23O2S3;!#L[3!sO%!s]$3;!#LSA2!#C{$3<!#LQ;B!wn%!#Rn%3!#Oh$!wv&!#NL-!#X{$Q3<!wfIGQ!wX'GQ!wJ'GQ!w<P2a!w<1!#83,1qQ23!#83$!sa$G!#56$!#60e9f6f3O=!sX$Ef0O1Q36g00`G!uU1>!uU$S3=!s3&9O2S3>!s3&:O2S3?!#OB$!#Nw-!#ON$1z!#f|'3@Q25!s{&27O2S3AO2!#OC+XQ1}Q!#OA1aZS3BQ1Xf1O2S3CQ!#OA+b8S3D!#N2+XQ2Y!s%$Zg00b\S3E!sB7Q2V!s=9[!xm$!#OV$zO2S3FQ2^g00c@S3G!s<$!z\$HO4Q2_O7!snA3Hg00ccS3I!sy&!uc%J!sc&O7S3Kg00dJS3LQ2YO1Q3KO8Q2`Q2d!#OF$!#O:$!#O1$i2H4__x!#:r$H!{W'2Q1zf0!|Q$f0!t/$O2!s?,!#VL$f1!s?&!y~-Hf0!#\^&4H!w]$!#P%$!t+$>!s+$!#Ov2!#=p/212@!#6%3!xj5!#U7%!#]i$!xQ>Q!xB,Q!x=9!wyB]Q2^Q!w^,!vo'!xVF!#3v$M!sf0!wL=!wD,!#`k,!wF$2!#TU$!w'5adrp,4H!uy$!w'D0!w'3S3Ng00dlS3O!#ao-g00eWS3P!#:G-1S3QO2S3Rg00f7Q1F!to$;O1S3SO2S3T!tu&!si,fTS3U!wh%!#nh$3VO2S3WQ3TO2g00g1S3X!wu$!uf%Xf!#C[$D!s4%!#T%$gVS3YQ22!u@%O1i2I1y!sM$I!sS%S3ZQ3RQ3Wg00h4!su&!s%/26!t%/!s19!sJ$!sS$a!tE%hZ!tP+i=Q26!tM&4O2i2J1m!s]$Ji2K1!#_M$K!#@L'adr!sk%!zV'Q3QQ3Vg00iaS3[g00jFS3\!tm,3PQ3P!te:3\!sr%Q3Pf0O1!#7?%D!w]-Q3VQ3!~n%!sz+q!si0P!sC$UQ!#kK$!s<%g00je!#BI'len!u%+!#B?$<O<OBS3]Q3TQ3T!tR'TO2O<g00kR!xC0^Q29!}J$5!s=0_!#;5%3!#Av%O3!#3B&!#B-,S3`!sM+Q23!#YE%3aQ3V!wC%l4Q1FQ3S!#=]%3Q1FO2S3b!#=v%!s?-3T!|+'S3c!#=N%!#d&%!sY$dg00l\S3eg00m8!s|%f1O3pB0000i2L2Ha!v<$LQ3dQ3e!t0'T!}'0L!#448!#ii&4O2!sX$!#4;&f6Q2ag00m\g00nB!t\'O2Q3beO1Q3cp-0p-0Q!zr0wQ2Sg00ncS3fg00oOS3g!v,$108S3hQ1XQ2A!s%-B!}U%iO1S3jO1S3kO2S3lQ!s\$Q!sW%3iO2S3m!s:0!sb'2S3n!s9'BO2S3oO3O3O3g010aS3pO2!tb%Q3f!sf'!t'+mQ!sT%Q!sM%!#6w$!s7$!#<N'11MS3q!sT$!s+%BQ1Xf4O2S3rf2Q!#e+%O4f1!sA&3O2O4!#7XAg011kS3s!#7$7!#=-V3MQ3IQ!#<v%!#yT%2S3t!#<{H!s]%2!s]+ug012OS3vQ!sh+O7!tf:g0136S3w!sB7f6O6S3x!tLBuQ3vQ3M!t7+!#:B,!#;69!v@:!tS:7O6S3y!uyH7O2!vf$!#?n+!tYC!s|?g013ZS3z!t/$HQ3tO3!t+0!t&_Q!#=,%t!#=mO!tZ,uO3S3{Q2^g014=Q!#Ca+FO2Q1<O3!#>,'!s$%!#>3@i2M4__x!#7G$Mi2N4__x!#I:$Ni2O4__x!#HS$Oi2P4__p!#C1$Pi2Q4__p!s^%Q!#3T5!#7C,f2O2!#PC%1f2!#77%f4!s9'!#R+%|!#Cl%f6Q25f4!#C}&25Q26f2f4O2!#MT'23f5!#>5&f4!s2$!#6-/!s+512H!s+$!#O7$N!s+$O!s+$P!s+$Qf0Q3@Q3`!#zN'lenf9!#6]%:!#W-'!#K,$4HlenO:!#n6&R7__sat15!s7$R!v1$!#A?Ii2S!sc&4!s7$S!si%i2T3z13!s3$Ti2U3H!s3&UO4Q3O!#P@&RQ1{O2S3}Q2:!#PV+W!s<&~!s<$g014`Q!sI$Q!s9$Q!#A3<!#@a&Q3]Q1{Q1{!#<q%1{O2O<Q3YQ2:O1O6Q3^Q!#;s&!#9?:!#7[,!#90,3kO1O1O2!#8r0jO2Q3n!#7u5!#Gp+!#7h,2O2f!s8+rf3!#7p+!#7dCQ!#7_P!#5WI!#40$4O2S40!#6sB!swA40!~y$!#6P&Q3y!#4xEg015HS41!t=X!#7g/6!#5-B!t3]2]!t3L!#MA\!wE+!t1,s!srU!#6i'40O3!#6f$5l!s9$tQ3FO3S42!#=3Ht!#N=/S43O7O8!#91e!u]j{!sr$!uB+!tm%!#9+H!#8|$!#8t$!#8l$!#8d$!#8\@!#8A+f3!#He+f!#^m$f5O!#8u+4Q2!#D6$6OS44!#G|%37Q!s2+!#Q^,6!#5P'26f4f7O2Q1yf6Q1z!#96$2f6!#tm$!#Hk-!sM$!s\+5!sk$1yf7!s\-7!t`%!#9K=!#9QM|Q3_!#Lg'uspf1!#9Q%2f3f9!#]O,!#9Q$;!#SY&212T!#8G&O;i2V2Hz!w'$Vf0O1i2W1sn200112W00021112E1112K!s[$W!#ct42!#g1:g016l!$-O%8f7f4O6!$#+==Q!$%':!$AO61!s+1!$@m645!$&:+45!$&:+46Q34!#tU90Q1GO2S47Q1|!sA5OO2Q!$F<$!s>1TO2Q1U!s>5!#o7'eO1S48!#o2+48!t]$O!#e/%g018Bp,1aO1O2S49!sp>1Q1QO1S4:O1S4;!sx-;!sx39L!sx,<!wS$:VS4=g01;^S4>f=f0!#Q[$!s$'!xs$!$'p@>!#xP:!wj'!w:$O3S4?!#pZ1=Q3>Q3?O5!w?=!uZ%F!sg&@O2S4A!wM$S4B!sR9N!sR&C!w^&S4D!sO2!#i3$UO3S4E!sj8!w\$O3S4FO2Q49O3S4G!sO9;!sO&HO2Q4<O3S4IQ4=Q4>f>!vh9!$$F8!$<'%tQ!$;=8!$,:2I!w%-!vs31@f@!#jf'@!#jf'@!#h1$4J!w33!ve%!vB%!v,%!ub%!u?+@!u?3!tW-i!$-1+!tW7A!tW+A!tW+A!tW&K!xd<1Q!xV%L!|}51Q!xE+!s>2!xB+!sV3!x1'!s>3!wx'!u\&Af1!u\/!$,5>2l!$3$+!$$@&D!$/`PC!|A;3!ve7C!ve+C!ve+C!ve&M!ve<4!ve&N!ve54!ve:4!ve:4!ve:4!ve4Df4!ve1!sT-5!t_&O!t_55!t_:5!t_:5!t_:5!t_4Ef5!t_,!$2SFH!$2S:!xZ+H!$2SM!uh%P!uh58!uh:8!uh:8!uh:8!uh4Hf8!uh/!sR-9!tB:9!tB:9!tB:9!tB4If9!tB'!#579p!va&!$4I6!vS1;!tt72O!tm5<!tm:<!tm4Lf<!tm,!sy+G!sy5=!sy:=!sy4Mf=!sy%!yjGP!yjDP!yjL?!ws:@!u1:@!u14Pf@!u1'!sN-A!sf:A!sf4QfA!#?:$!uoET!uoDT!uoLC!to:D!to4TfD!#Im&!sL+E!sL4UfEO!$RQGX!u;DX!u;LG!tU4XfHO3g01<m!yB&!t5%!#q#'lenfOfN!#[Y$Q3N!#I1%fIp,1af=f9f5f1fQOA!uA1=!s%$!$=~446fR!#9l31f0!s<,!uR%29!u'%f!#H77!#H=-!s/%h!#H:4O1S4Q!#H<,Q!#H<'O3!t'H!s%/g!t-7O1S4R!t0-R!t0-!xn21!$L,6pQ1b!uo$!#Kp2!x7$3Q4=g01>=S4SfK!#>^+i2X3pc!$a&$X!#GH7!wF<LQ4?fS!wF8S!wFB!vi$O3S4T!v\4!uz$O3S4UO3O2S4V!up-!$L'6!t:$!ui<Q4SfL!ud,!u]1!|>G]!|>D]!$M$F!vc<NQ4?fU!vc8U!#FZ1!v$DU!v$CN!v$5!ti>OQ4?fV!ti42f0!s<,!ti6@f2!$Gm$!tp6V!tpCO!#ia$!tp,!wjGa!wjDa!wjD!uv6QQ4?fX!uv44f0!s<,!uv52m!uo7X!uoCQ!#EB+!tX5RQ4?fY!tX45f1!s<,!|x21Q!|j-1Q!|\%!tt-!yW8Y!ttCR!#EW&!w]Ge!w]De!#K/PTQ4?f[!u}47f3!s<,!u}24!u}/4!u}4!$G|$!zk:\!v+CU!#Es&!tA05!tA/5!w@5s!t:7]!t:CV!#Ek$!w>Gi!w>Di!w>C!uC+7!uC/7!v^7<!v^<`!uJCY!#FH$!su0=!su<a!suCZf=O!#A:Gm!v?Dm!#F@M!t~;c!t~C]f@O3!$T_%1@f^!#^B,3O1!#;L%WO2S4X!sI$!wJ$!$cf&!$Cy&S4Y!si,nQ4WO2Q4YfmQ4XfEQ4Wg01?GS4Z!$-~&!xG%6Q15O1S4[Q4WQ4WO3S4\!sB&4[!#_r03O1!t[+]!sR&^!sR77!sM+_!sM&`!sM74!sM+a!sM&b!sM7Q!sM+c!sM&d!sM7d!sM+e!sM&f!sM,38!s:$!s7-9!s724C!s\&g!s:,2F!s:&h!v0:dO1S4i!tG+j!sU&k!sU79!sM+l!sM&m!s|:8!w--n!sR&o!u1-:!u12!sc/!$Ub$!sc&p!sc&q!sR72Q1J!sR-r!sR&s!tc:!sR/t!sR&u!s~:M!sR-v!sR&w!s~:!sR/x!sR&y!s~:R!sR-z!sR&{!s~:!sR/|!sR&}!s~94:!sR-~!sR%50!s~9!sR/51!sR&2!sR7f!sM+3!wv>1e!sv-4!sO<2Q4i!sO-5!sx>!sO06!sO%4!$`P%!s$7S57!sC?8O2S59!#3:%4ZQ3@Q3AQ59!s/%g01?dS5:Q!#4A$AQ4TO3S5;!s6,UO3S5<Q59Q5;g01@@S5=Q4\Q58Q2aQ4[Q4WO2S5>O3S5?i2Y2H!$/V$YQ5<Q5!$`w$Yf9O6i2Z2H!#5A$Zi2[2H!#7'$[!$K2&!$Q\$!$+f%p,2HaO5g01@ZS5@!t6%Q4!t4$AeO2O6!#UZ%WO2f0!sB$!#5n,!#5X-4@!w2+!#5C$!#4z$!|b%!|<%!{n%!{H%!zz%!zT%!z-%!y`%52!wK>S5BO2S5C!w+4C!s/':Q5;!v/$C!s/$!v`%BQ!vU%D!vO-D!vO,!vI%!vCEQ!v>,SO3S5E!v>&!#:v&AQ!%<`0!#9Z'_Q4@O2!#:/,Q1|!#:'&fWQ1@fB!sH$f1!vd$!#9o0!t@&@O3S5F!w51!s:$G!s:-]!s:$!s7-_!s73p!s73r!s73t!s73v!s73x!s73z!s73|!s73~!s7251!s7%!xY;S5HO2S5IO2S5J!x\4J!x\,!vo%B!|]&K!s6,!|]$LQ5JQ5Kg01A1S5MQ5FQ5IQ5=Q5GQ5H!|f'@O2O3O3S5N!y6'LQ!s2'f:!y6U@!y6$!y32BQ1GO2!#g-$!u}%1=f?!#DY-?!u'$!#Bk,!#Bb2EfAfi!#IA3!#@l&!sA,O!#^^,4AQ1IO3S5O!#Da/0!$\9$5PQ1@fr!s3$O3!sH39O2S5Q!sH&9!sH7:O2S5R!sH&:!#Y%+AKS5SfE!#s?0i2\2r!{\%\S5TO2f7!up&@!u}%!|>%4T!t-$!up0cQ4?fj!uq4Ff0!s<,!vY@Hf2fl!vY=l!vY1!vK/!vA%u!vN&!#eK/!v:%u!vG&V!sA0R!sA&!v@$W!#F>$5SfH!v11!v'%O2i2]2M!%4D$]!s:$XS5X!u92bQ4?!xR,S5Y!y-,Q4T!xl/g01BZfFQ1@fs!$ny$5Z!s3&}O2S5[!s3%30O2S5\f4f3!{J&]fAf0f=O!$cB$?!$qp$!wh'U!wh,UQ!tl+!tU1U!tU2D2fFQ5ZQ5[Q!t7C!$tq,2!s/$!s'$!xA>Df@fh!xA=h!{t87!{t$!{,2!$ol&q!s0$!sE5}!sE+}!{k70!sE'30!#Kp&5SfD!xX9!uG&5T!#N3Ft!#N3Ct!#_/F!s}3GfCfk!vX=k!{sCt!#363!{p%t!#3+3!{m%t!~z,Q5SfG!v81!tn5HfD!}c61!}c:!xH&L!xH51!#{}$5!#~S439O2Q!}h1!s>%:O2Q!}e0!#~S,!wxGx!wxDx!#Z^PJfFfn!v&4!%/C&!sA,!v&0N!v&54!$#%'x!#8<64!$#>'x!#8964!v8%!sE%!x:/K!#~,-!tP-O!tP55!tP+y!tP75!tP+y!tP75!tP+y!tP1L!#}v+!wgG|!wgD|!#WnH4P!uY58!uY+|!uY78!uY+|!uY78!uY+|!uY1O!#}g+!sW09!t=+}!t=79!t=+}!t=79!t=+}!t=1P!#}b&!vnFp+01A!vqC!sK$!#[dK;!uL'p+01@!uO7<!uO'!tL%!uR6<!uR'!sH&!uU/S!#~J&!sX0=!sz/B!sz7=!sz/B!sz1T!#~K$!vOJE!vOGE!#_5M!u1-D!u144J!sA&E!u&1W!#~D$!sO-K!sO&F!sO1XfAO3!uQJI!uQG!%;;I4M!t^&H!t^1[fDO3Q!%;<Dp+01L!t^GL!t^>fE!%;<<p+01!%;?;F!%;?BF!#d4%s!s>&!tY$KfF!tY4!{&%!%;>2p+01!%;A2S5]!tN+E!%;D&+01A!sG,^!tT2E!%;H$5_!tW$S5`!tZ,JfEO2S5a!%;K&!~I%~O3S5bO2S5cO2g01EIS5dQ1bQ!tJ-y!$9{5!t~%!#Gl$e!s6,9O2S5f!s6,:O2S5g!$:2+S5hQ5^fuQ!t3&h!t3+\fX!uR0Q5^fTfAO6!%<#$5`Q5c!#T1+\!u^&i!s6$?!#T4%s!#g9'5j!sR'!%=>4!t4&!#hg2S5kO2O2Q!sa%!$L+'r!s1,?!sw3!%HY$!tF$i2^1l!tK$^!%>`&sO2Q5kf}O6Q5ifLO6Q5_f0Q1m!#Ui81mO3S5l!#UU/!s:%m!#UX/!s:%n!s:-a!s:&!#dZ,4c!s:&p!s:-e!s:&!#dE-m!s:&r!sN-C!s:$!s7,2F!s724H!s73!sH4j!s73l!s73n!s73p!s73r!s73t!s73v!s73x!s73z!s73|!s73~!s7251!s733!s734!s735!s736!s7%!#b^>!s$1S5sO2S5tO2S5uO2S5vO2S5wO2S5xO2S5yO2S5z!#Y13z!#Y12\!#Y1%{!s6,UO3S5|Q5zQ5{Q5MQ5lQ5y!s/$mQ5x!s/$nQ5w!s/$oQ5v!s/$pQ5u!s/$qQ5tQ5=Q5rQ5s!#YY%1mO2!$v1$!s$'S5}!{c$YQ5|Q!s2'fT!#YcS1mQ5!#Yc'2rQ5aQ5b!vp$@Q4[f0g01FV!x,0Wf1!s60@!s62]!s62_!s6138!s629!s62:!sf2p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!yoCQ!#8`'H!$ol$@p+01Mf2O2O3!#=%$!v[%2O3g01GiS5~!s8%Q4[!sc,Jf0!sc+Of0O2!#6_%D!#70+`!#i?$60!#70/!sX%!sA$!#7:'61!s\,}!s\&2Q!s<-p+01N!s?&3!s?$aQ1=Q63O2Q62fd!#h}/!#kb<!{s,`!{s%64!s6,UO3S65Q59Q64!#k,'Q65!#k9+X!zsO!#jr%60fO!tl1!#iJ?64!t@$C!tR$D!tR-D!tRW!#i-&@fI!#lF$4!#lF8!#l5/b!s+$d!s+$!#x~,1m!#ld+g!s+$!#xQ,4H!#q514F!sT,k!s+$m!s+$oQ!#pj?66O2S67!v@367!v@367!v@$=Q4\Q66!#ld$68!vN,!s2'!vNQ!#ld&!#3o'f3f0!sg&!#^c$!uW,@f2!ug0]!s62_!s6138!s629!s62:!sf2p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!#3TC!v//3!v/2!s61_!s6138!s629!s62:!sf2p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!v/AQ!#5v,4!#5v,4!#6[0@f4O3Q!#6V%!#:|$!s^'L!#6V,Q!#6V6I!#6L4Q!#o@%!sO$2!sO5Q1If0!%]<2I!t5+P!se$p+01N!#33$K!s7$fCO6f5!{f<]!u:$!xM/4!xM2!s619!s62:!sf2p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!xMB!uu/5!uu25!uu2!s619!s62:!sf2p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!uu?Q!zb-6!zb-6!{B1]f6!{B,]Q!{B/N!{B-S!#>r8dQ4]O2S69!{L5S!sA$!#>r+:!#>\/B!s_&;Q!s?2R!s?&<!s?$!#>u$<O2Q6;fh!to$!#|s7]O3S6=!x^/!s:&>!xb/!s:&?!s:-a!s:&@!s:-c!s:&A!s:-e!s:&B!y&-8!s:$!s7-9!s724C!s\&C!s:,2F!s:&D!sN-j!s:&E!s:-l!s:&!$#A-n!s:&!$#A,3:!tC3p!sK&H!s:-r!s:&I!s:-t!s:&J!s:-v!s:&K!s:-x!s:&L!s:-z!s:&M!s:-|!s:&N!s:-~!s:&O!s:,51!s:&P!s:-3!u;254!s735!s736!s7%!$27?6Q!sA=RO2S6SO2S6T!#@N3T!#EV2d!#EV%U!s6,UO3S6VQ6TQ6UQ5MQ6=Q6SQ5=Q6>Q6R!$$Q&!{2$WO3O3S6X!#@~&VQ!s2'f\!#@~T]Q4>!#Mo&69fS!{|3!{n0@!w3&Y!s@$!{t$!{f%!y5%!y#%!xq%!xc%!xU%!xG%!x9%!x'%6P!w1:S6ZO2S6[O2S6\O2S6]!vm4]!#D=,U!uu$]!vS-\!s/$YQ6[!v\'ZQ!vQ%O3S6^!vS-^!vS`!$+%+@fM!w`$f8!vZ9!vF0!~x$!~j%!~\/1m!zO+!~=%!~/0H!zl24F!sT,!~C$!~5%6GQ!za?_O2S6`O2S6a!vr4a!vr4a!vr-`!vi'_!vi&S6b!vg-b!vg_!#H<+7!#?T;_f6!#5p/8!s629!s62:!s614p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!#<M?!uc/7!uc2!s619!s62:!s614p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!uc=Q!#>P,!#r`+Sf8!#?00_f8!#?0+_Q!#?0-P!#?0,U!#?08fQ4!{U$c!#?04U!sA$!#?0+d!#>o/D!s_&eQ!s?2T!s?&f!s?$!#?0$fO2Q6efj!to$!#?07_O3S6!$Lp,4]!s:&!#SE-_!s:&i!s:-a!s:&j!s:-c!s:&!$L},4e!s:&!#gF,38!s:$!s7-9!s724C!s\&!#gh,2F!s:&!#gh-j!s:&!#gh-l!s:&!#gh-n!s:&!#gh,3:!tC3p!sK&!#gy-r!s:&!$M<,4t!s:&t!s:-v!s:&!$M8,4x!s:&v!s:-z!s:&!$M4,4|!s:&x!s:-~!s:&!$M0,51!s:&z!s:-3!u;254!s735!s736!s7%!#?0@{!s?;|O2S6}O2S6~O2S70!#7P270!#?32f!#?3$71!s6,UO3S72Q70Q71Q5MQ6gQ6~!s/$hQ6}Q5=Q6iQ6|!#?<&_O2S7!#f/&7!$JM&72Q!s2'f^!#8$T_!#?>-cfU!|23!{|0@!wA%75!s@$!|&$!{t%!yC%!y5%!y#%!xq%!xc%!xU%!xG%!x9%6z!w?8S76O2S77O2S78O2S79O2S7:!v{4:!v{,71!ux$:!va,79Q5MQ75Q78!vj&77!vj&76Q7!#ij+7;!va-;!va`!#?L-O!wp$f:!vh9!vT0j!s+$k!s+$!~x-1m!zk+!~Y%!~K0H!{024F!sT,!~_$!~Q%6qQ!z}<7<O2S7=O2S7>O2S7?!w$4?!w$4?!w$->!vw'=!vw'<!vw+S7@!vu-@!vu_!#?Z+9!#?Z:38f8!#6B0!s62:!s614p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!#<e=!uQ/9!uQ2!s61:!s614p!s62r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!uQ;Q!#>V,!$10+Uf:!#?6/38f:!#?6'38Q!#?6-R!#?6,W!#?6-fEf;!y7<9!sw$!vT/:!vT2!s61r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!vT<!u?/;!u?2;!u?2!s61r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!u?9Q!x3-<!x3-<!xk19f<!xk,9Q!xk/T!xk-Y!xk0Cf=!xk<:!sw$!vB/!s61r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!vB:!u,/=!u,2!s61r!s62t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!u,7Q!wg->!wg->!xG1:f>!xG,:Q!xG/V!xG-[!xG0Af?!#Py;p!sw$!v0/!s61t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!v08!ts/?!ts2!s61t!s62v!s62x!s62z!s62|!s62~!s6151!s6$!ts5Q!wC-@!wC-@!#OA0pf@!#OA+pQ!w{/X!w{-]!#OA8nQ4pO2S7A!#OA4]!sA$!#OA'7B!#O$/L!s_&CQ!s?2\!s?&D!s?$aQ1=Q7DO2Q7Cfr!to$!#OA7pO3S7!#e9-]!s:&!#e9-_!s:&!$eT-a!s:&!#e$-c!s:&!#e$-e!s:&!#e$,38!s:&!#e$,39!s:&!#e$-C!s:&!#e$,2F!s:&!#e$-j!s:&!#e$,4l!s:&!#e$,4n!s:&!uz-3:!s:&R!sN-p!s:&S!s:-r!s:&T!s:-t!s:&U!s:-v!s:&V!s:-x!s:&W!s:-z!s:&X!s:-|!s:&Y!s:-~!s:&Z!s:,51!s:&[!s:-3!s:$!s7-4!s735!s736!s7%!#BL<S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7fO2S7gO2S7hO2S7iO2S7jO2S7k!#Gl3k!#Ok2n!#Ok%l!s6,UO3S7mQ7kQ7lQ5MQ7EQ7j!s/$FQ7i!s/$GQ7h!s/$HQ7g!s/$IQ7f!s/$JQ7e!s/$KQ7d!s/$LQ7c!s/$MQ7b!s/$NQ7a!s/$OQ7`!s/$PQ7_!s/$QQ7^!s/$RQ7]Q5=Q7SQ7\!#Q#&!||$nO3S7o!$8;-!s$3S7p!#Ih&mQ!s2'ff!#IhTp!#QB,7Af]!~33!}}0@!y9&q!s@$!~'$!}u%!{;%!{,%!zw%!zi%!z[%!zM%!z?%!z1%7[!y76S7rO2S7sO2S7tO2S7uO2S7vO2S7w!xU4w!#MC,l!u{$w!x;-v!s/$qQ7u!xD't!xD's!w9'rQ7n!vo/x!vo-x!vo`!#QP-W!xA$fB!vv9!vb0H!s+$I!s+$!#5/,1m!w<&y!s@$M!s+$!#4W-H!sF&!#Z;,4!#5#&{!sT$O!s+$P!s+$QQ!}1%|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8!#Uy38:!wZ38:!wZ,8!#Uy$FQ88!wQ&87!s/$HQ86!s/$IQ85!s/$JQ84!s/$yQ83!s/$MQ82!s/$NQ81!s/$zQ80!s/${Q7~!s/$OQ7}!s/$PQ7|!s/$QQ7]Q!|VB8!#W7'mQ!s2'!xeY!#S@+A!#Ay;rf!$xx1!s62v!s62x!s62z!s62|!s62~!s6151f!$xq8!ta0A!ta2!s61v!s62x!s62z!s62|!s62~!s6151!s6$!ta3Q!#@u,B!#@u,B!#AU0rfB!#AU+rQ!#AU-Z!#AU,_!#AU8pQ4rO2S8<!#AU4_!sA$!#AU'8=!$AX2!s_$>Q!s?2^!s?&?!s?$aQ1=Q8?O2Q8>ft!to$!#AU7rO3S8!$%>-]!s:&!$%>-_!s:&!#u`,4a!s:&!$$t,4c!s:&!#uk-e!s:&!#7b,38!s:&!#Ba,39!s:&!#Ba-C!s:&!#Ba,2F!s:&!#Ba-j!s:&!$$c-l!s:&!$$c-n!s:&!#Ba,3:!s:&!$$c-p!s:&!#50-r!s:&!#Ba-t!s:&!#Ba-v!s:&!w-/x!s:&!#Ba-z!s:&!#Ba-|!s:&!#Ba-~!s:&!#Ba,51!s:&!#Ba,53!s:$!s7-4!s735!s736!s7%!#AU:S8WO2S8XO2S8YO2S8ZO2S8[O2S8\O2S8]O2S8^O2S8_O2S8`O2S8aO2S8bO2S8cO2S8dO2S8eO2S8fO2S8g!#7M3g!#AX2p!#AX$8h!s6,UO3S8iQ8gQ8hQ5MQ8@Q8f!s/$AQ8e!s/$BQ8d!s/$CQ8c!s/$DQ8b!s/$EQ8a!s/$FQ8`!s/$GQ8_!s/$HQ8^!s/$IQ8]!s/$JQ8\!s/$KQ8[!s/$LQ8Z!s/$MQ8Y!s/$NQ8XQ5=Q8OQ8W!#Aa&!}0$j!#7l$k!#83@!$[m$YQ8iQ!s2'fh!#83Tr!#Ac,8<f_!~A3!~30@!yG&m!s@$!~9$!~'%!{I%!{;%!{,%!zw%!zi%!z[%!zM%!z?%8V!yE4S8nO2S8oO2S8pO2S8qO2S8!v/$sO2S8t!xc4t!xc,8h!u~$t!xI-s!s/$mQ8r!xR'q!xR'p!wG'o!wG'nQ!w<%!v},u!v}-u!v}`!#Aq-Y!xQ$fD!w+9!vp0C!s+$D!s+$!#5K,1m!wJ&v!s@$H!s+$!#4s-H!sF&!#uj-!#5C&x!sT$J!s+$K!s+$LQ!}J%yO2S8zO2S8{O2S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S9!$NF397!we397!we,96!w\&95!w\&94!s/$CQ93!s/$DQ92!s/$EQ91!s/$vQ90!s/$HQ8~!s/$IQ8}!s/$wQ8|!s/$xQ8{!s/$JQ8z!s/$KQ8y!s/$LQ8YQ!|dB98!xe,!s2'!xeY!#Aq+C!#Aq;tfB!#?~1!s61x!s62z!s62|!s62~!s6151!s6$!#?~3!tO/C!tO2!s61x!s62z!s62|!s62~!s6151!s6$!tO1Q!#@m,D!#@m,D!#AM0tfD!#AM+tQ!#AM-\!#AM,a!#AM8rQ4tO2S9!$DI5a!sA$!#AM'9!$D00P!s_&;Q!s?2`!s?&<!s?$aQ1=Q9<O2Q9;fv!to$!#AM7tO3S9!$DI1!s:$!$DI1!s:$!$DI1!s:$!$DI1!s:$!$DI1!s:$!$DI1!s:$!#B1,39!s:&!#B1-C!s:&!#3d,2F!s:&!#]l-j!s:&!#B1-l!s:&!#]l-n!s:&!#4<,3:!s:&!#B1-p!s:&!#B1-r!s:&!#]l-t!s:&!#B1-v!s:&!#B1-x!s:&!#B1-z!s:&!#B1-|!s:&!wj/~!s:&!#B1,51!s:&!#B1,53!s:$!s7-4!s735!s736!s7%!#AM8S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9e!#7+3e!#AP2r!#AP$9f!s6,UO3S9gQ9eQ9fQ5MQ9=Q9d!s/$>Q9c!s/$?Q9b!s/$@Q9a!s/$AQ9`!s/$BQ9_!s/$CQ9^!s/$DQ9]!s/$EQ9\!s/$FQ9[!s/$GQ9Z!s/$HQ9Y!s/$IQ9X!s/$JQ9W!s/$KQ9V!s/$LQ9UQ5=Q9MQ9T!#AY&!}<$h!#7V&i!#7u@j!#7u%9gQ!s2'fj!#7uTt!#A[,99fa!~O39!$Ft1!yU$k!s@$!~G$!~9%!{W%!{I%!{;%!{,%!zw%!zi%!z[%!zM%9S!yS2S9lO2S9mO2S9nO2S9oO2S9pO2S9qO2S9rO2S9s!xq4s!xq,9f!v%$s!xW-r!s/$kQ9q!s/$>Q9p!s/$?Q9o!wU'n!wU'm!wU'lQ!wJ'!w3,t!w3-t!w3`!#Ai-!xa%fF!w:9!v~0@!s+$A!s+$!$GT1!wX$u!s@$E!s+$!#57-H!sF&!$8i-!#5_&w!sT$G!s+$H!s+$IQ!}c%xO2S9yO2S9zO2S9{O2S9|O2S9}O2S9~O2S:0O2S:1O2S:2O2S:3O2S:4O2S:5O2S:6!wp3:6!wp3:6!wp,:5!wg&:4!wg&:3!s/$@Q:2!s/$AQ:1!s/$BQ:0!s/$uQ9~!s/$EQ9}!s/$FQ9|!s/$vQ9{!s/$wQ9z!s/$GQ9y!s/$HQ9x!s/$IQ9WQ!|rB:7!xe,!s2'!xeY!#Ai+E!#Ai;v!%1]$!#8J+!s62z!s62|!s62~!s6151!s6$!#@01!t=/E!t=2!s61z!s62|!s62~!s6151!s6$!t=/Q!#@e,F!#@e,F!#AE0vfF!#AE+vQ!#AE-^!#AE,c!#AE8tQ4vO2S:8!#AE4c!sA$!#AE':9!$^O2!s_$:Q!s?2b!s?&;!s?$aQ1=Q:;O2Q::fx!to$!#AE7vO3S:<!s:-]!s:&!#6>-_!s:&!#AY-a!s:&!#AY-c!s:&!#AY-e!s:&!#AY,38!s:&!#AY-9!s:&!#\d-C!s:&!#AY,2F!s:&!#mH-j!s:&!#3H-l!s:&!#AY-n!s:&!#AY,3:!s:&!#No-p!s:&!#AY-r!s:&!#AY-t!s:&!#AY-v!s:&!#AY-x!s:&!#AY-z!s:&!#AY-|!s:&!#AY-~!s:&!w~-51!s:&!#AY-3!s:$!s7-4!s735!s736!s7%!#AE6S:SO2S:TO2S:UO2S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2S:^O2S:_O2S:`O2S:aO2S:bO2S:cO2S:dO2S:!#AH3:!#AH3t!#AH$:f!s6,UO3S:gQ:eQ:fQ5MQ:<Q:d!s/$=Q:c!s/$>Q:b!s/$?Q:a!s/$@Q:`!s/$AQ:_!s/$BQ:^!s/$CQ:]!s/$DQ:\!s/$EQ:[!s/$FQ:Z!s/$GQ:Y!s/$HQ:X!s/$IQ:W!s/$JQ:V!s/$KQ:U!s/$LQ:TQ5=Q:MQ:S!#AQ&!}H$!#=,'S:!#7_A!#AS&:gQ!s2'fl!#7_Tv!#AS,:8fc!~]3!~O0@!yc&k!s@$!~U$!~G%!{e%!{W%!{I%!{;%!{,%!zw%!zi%!z[%:R!ya0S:lO2S:mO2S:nO2S:oO2S:pO2S:qO2S:rO2S:sO2S:!#\63:!#\6,:f!v+$t!xe-s!s/$kQ:r!s/$=Q:q!s/$>Q:p!wc'o!wc'n!wc'm!wc'lQ:h!wA5u!wA-u!wA`!#Aa-]!xq$fH!wH9!w40?!s+$@!s+$!#6',1m!wf&v!s@$D!s+$!#5S-H!sF&!#\L1!s:$x!sT$F!s+$G!s+$HQ!}|%yO2S:zO2S:{O2S:|O2S:}O2S:~O2S;0O2S;1O2S;2O2S;3O2S;4O2S;5O2S;6O2S;!#\L3;7!w{3;7!w{,;6!wr&;5!wr&;4!s/$?Q;3!s/$@Q;2!s/$AQ;1!s/$vQ;0!s/$DQ:~!s/$EQ:}!s/$wQ:|!s/$xQ:{!s/$FQ:z!s/$GQ:y!s/$HQ:WQ!}$B;8!xe,!s2'!xeY!#Aa+G!#Aa;xfF!#@:1!s61|!s62~!s6151!s6$!#@:/!t'/G!t'2!s61|!s62~!s6151!s6$!t',Q!#@],H!#@],H!#A=0xfH!#A=+xQ!#A=-`!#A=,e!#A=8vQ4xO2S;!#[\5e!sA$!#A=';:!$`\2!s_$;Q!s?2d!s?&<!s?$aQ1=Q;<O2Q;;fz!to$!#A=7xO3S;!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1!s:$!#[\1x!#A=2x!#A=2x!#A=2x!#A=7S;TO2S;UO2S;VO2S;WO2S;XO2S;YO2S;ZO2S;[O2S;\O2S;]O2S;^O2S;_O2S;`O2S;aO2S;bO2S;cO2S;dO2S;eO2S;fO2S;!#v43;!#v43v!#A@$;h!s6,UO3S;iQ;gQ;hQ5MQ;=Q;f!s/$>Q;e!s/$?Q;d!s/$@Q;c!s/$AQ;b!s/$BQ;a!s/$CQ;`!s/$DQ;_!s/$EQ;^!s/$FQ;]!s/$GQ;\!s/$HQ;[!s/$IQ;Z!s/$JQ;Y!s/$KQ;X!s/$LQ;W!s/$MQ;V!s/$NQ;UQ5=Q;OQ;!#[t'!}T$!#r9,S;!#lo@;!#vU&;iQ!s2'fn!#7ITx!#AK,;9fe!~k3;!#[x1!yq$m!s@$!~c$!~U%!{s%!{e%!{W%!{I%!{;%!{,%!zw%!zi%;!#[x-S;nO2S;oO2S;pO2S;qO2S;rO2S;sO2S;tO2S;uO2S;vO2S;!$9F3;!$9F,;h!v/$w!xs-v!s/$mQ;u!s/$>Q;t!s/$?Q;s!wq'r!wq'q!wq'p!wq'o!wq'nQ!wf/!wO,x!wO-x!wO`!#AY-_!y%$fJ!wV9!wB0@!s+$A!s+$!#\<1!wt$y!s@$E!s+$!#\<1!sF$!$9r1!s:${!sT$G!s+$H!s+$IQ!~=%|O2S;}O2S;~O2S<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2S<!$9r3<:!x-3<:!x-,<9!w}&<8!w}&<7!s/$@Q<6!s/$AQ<5!s/$BQ<4!s/$yQ<3!s/$EQ<2!s/$FQ<1!s/$zQ<0!s/${Q;~!s/$GQ;}!s/$HQ;|!s/$IQ;YQ!}6B<;!xe,!s2'!xeY!#AY+I!#AY;zfH!#@D1!s61~!s6151!s6$!#@D,!sq/I!sq2!s61~!s6151!s6$!sq'Q!#@U,J!#@U,J!#A50zfJ!#A5+zQ!#A5-b!#A5,g!#A58xQ4zO2S<!$8:5g!sA$!#A5'<!$7y0V!s_&>Q!s?2f!s?&?!s?$aQ1=Q<?O2Q<>f|!to$!#A57zO3S<!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!w-/x!s:&!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1!s:$!$8:1z!#A52z!#A52z!#A52z!#A55S<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`O2S<aO2S<bO2S<cO2S<dO2S<eO2S<fO2S<gO2S<hO2S<iO2S<jO2S<!$Rx3<!$Rx3x!#A8$<l!s6,UO3S<mQ<kQ<lQ5MQ<@Q<j!s/$AQ<i!s/$BQ<h!s/$CQ<g!s/$DQ<f!s/$EQ<e!s/$FQ<d!s/$GQ<c!s/$HQ<b!s/$IQ<a!s/$JQ<`!s/$KQ<_!s/$LQ<^!s/$MQ<]!s/$NQ<\!s/$OQ<[!s/$PQ<Z!s/$QQ<Y!s/$RQ<XQ5=Q<SQ<!$8j'!}`$n!#6l0!$J#@<!$SW&<mQ!s2'fp!#73Tz!#AC,<<fg!~y3<!$8r1!z#$q!s@$!~q$!~c%!|%%!{s%!{e%!{W%!{I%!{;%!{,%!zw%<!$8r+S<rO2S<sO2S<tO2S<uO2S<vO2S<wO2S<xO2S<yO2S<!vC${O2S<|!yC4|!yC,<l!v2$|!y%-{!s/$qQ<z!s/$AQ<y!s/$BQ<x!x#'w!x#'v!x#'u!x#'t!x#'s!x#'rQ!wt1!w],}!w]-}!w]`!#AQ-a!y9$fL!wd9!wP0C!s+$D!s+$!$9R1!x&$~!s@$H!s+$!$9R1zO3S=!&TL,4!#6[%=1!sT$J!s+$K!s+$LQ!~V$=2O2S=3O2S=4O2S=5O2S=6O2S=7O2S=8O2S=9O2S=:O2S=;O2S=<O2S==O2S=>O2S=!%#>3=?!x93=?!x9,=>!x0&==!x0&=<!s/$CQ=;!s/$DQ=:!s/$EQ=9!s/$~Q=8!s/$HQ=7!s/$IQ=6Q5MQ=0Q=5!s/$1Q=4!sA$JQ=3!s/$KQ=2!s/$LQ<]Q!}DB=@!xe,!s2'!xeY!#AQ+K!#AQ;|fJ!#@N1J!#@N1J!#@N-!s_/K!s_2K!s_2K!s_+Q!#@M,L!#@M,L!#A,0|fL!#A,+|Q!#A,-d!#A,,i!#A,8zQ4|O2S=!$lp5i!sA$!#A,'=!$lW0X!s_&CQ!s?2h!s?&D!s?$aQ1=Q=DO2Q=Cf~!to$!#A,7|O3S=!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!uz-3:!s:&!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1!s:$!$lp1|!#A,2|!#A,2|!#A,2|!#A,3S=\O2S=]O2S=^O2S=_O2S=`O2S=aO2S=bO2S=cO2S=dO2S=eO2S=fO2S=gO2S=hO2S=iO2S=jO2S=kO2S=lO2S=mO2S=nO2S=oO2S=pO2S=q!#5X3q!#A02z!#A0$=r!s6,UO3S=sQ=qQ=rQ5MQ=EQ=p!s/$FQ=o!s/$GQ=n!s/$HQ=m!s/$IQ=l!s/$JQ=k!s/$KQ=j!s/$LQ=i!s/$MQ=h!s/$NQ=g!s/$OQ=f!s/$PQ=e!s/$QQ=d!s/$RQ=c!s/$SQ=b!s/$TQ=a!s/$UQ=`!s/$VQ=_!s/$WQ=^!s/$XQ=]Q5=Q=YQ=!$m`'!}l$t!#6V2uO!#6s;O3S=v!#6u%=sQ!s2'fr!#6uT|!#A;,=Afi!#3/2=!$ml1!z5$w!s@$F!s+$!~q$!|7%!|%%!{s%!{e%!{W%!{I%!{;%!{,%=!$ml&S=xO2S=yO2S=zO2S={O2S=!v/$}O2S=~O2S>0O2S>1O2S>2O2S>3O2S>4!yQ3>4!yQ,=rQ=sQ>4!y7,>3!s/$wQ>2!s/$FQ>1!s/$GQ>0!x5'~!x5'}!x5'|!x5'{!x5'z!x5'y!x5'xQ!x&3!wk+>5!wk,!s2'!wkZ!#AI-c!yI$fN!wr9!w^0H!s+$I!s+$!$nh1|O3S>6!s@$M!s+$!$nh1!sF$7!s:-!#6w%>8!sT$O!s+$P!s+$QQ!~o$>9O2S>:O2S>;O2S><O2S>=O2S>>O2S>?O2S>@O2S>AO2S>BO2S>CO2S>DO2S>EO2S>F!xD4F!xD4F!xD-E!x;'D!x;'C!s/$HQ>B!s/$IQ>A!s/$JQ>@Q5MQ>6Q>?!s8$MQ>>!s/$NQ>=!sA$7Q><!s/$8Q>;!sA$OQ>:!s/$PQ>9!s/$QQ=cQ!}RB>G!xe-G!xe_!#AI+M!#AI;~fL!#@X1L!#@X+!sM/M!sM2M!sM&Q!#@E,N!#@E,N!#@}0~fN!#@}+!s+$!s^+f!#@},k!#@}8|Q4!~&$H!#@}4k!sA$!#@}'>I!#@d/Z!s_&JQ!s?2j!s?&K!s?$aQ1=Q>KO2Q>Jp+01A!tr$!#A$7~O3S>!#?L-]!s:&!#XG-_!s:&!{{/a!s:&!#?L-c!s:&!#?L-e!s:&!#?L-8!s:&!#?L,39!s:&!#?L-C!s:&!#?L,2F!s:&!#?L-j!s:&!#?L-l!s:&!#?L-n!s:&!#?L,3:!s:&!#?L-p!s:&!#?L,4r!s:&!#?L,4t!s:&!&t{-v!s:&]!s:-x!s:&!''Q,4z!s:&_!s:-|!s:&!''R,4~!s:&a!s:,51!s:&!''S,53!s:$!s7-4!s735!s736!s7%!$0r/>cO2S>dO2S>eO2S>fO2S>gO2S>hO2S>iO2S>jO2S>kO2S>lO2S>mO2S>nO2S>oO2S>pO2S>qO2S>rO2S>sO2S>tO2S>uO2S>vO2S>wO2S>xO2S>y!#5:3y!#A'2|!#A'$>z!s6,UO3S>{Q>yQ>zQ5MQ>LQ>x!s/$MQ>w!s/$NQ>v!s/$OQ>u!s/$PQ>t!s/$QQ>s!s/$RQ>r!s/$SQ>q!s/$TQ>p!s/$UQ>o!s/$VQ>n!s/$WQ>m!s/$XQ>l!s/$YQ>k!s/$ZQ>j!s/$[Q>i!s/$\Q>h!s/$]Q>g!s/$^Q>f!s/$_Q>e!s/$`Q>dQ5=Q>aQ>c!#A4&!}{$|!#6C4}O3!s$=S>~!#6b%>{Q!s2'ft!#6bT~!#A6,>Hfk!#3=2!#3//@!zC%?0!s@$M!s+$N!s+$!|E$!|7%!|%%!{s%!{e%!{W%!{I%!{;%>b!zA$S?1O2S?2O2S?3O2S?!s:$5O2S?6O2S?7O2S?8O2S?9O2S?:O2S?;O2S?<O2S?=!y_3?=!y_,>zQ>{Q?=!yE,?<Q5MQ?0Q?;!s8$MQ?:!s/$NQ?9!xC&?8!xC&?7!xC&?6!xC&?5!xC&?4!xC&?3!xC&?2!xC&?1Q!x85!wy+?>!wy,!s2'!wyZ!#AD-e!yY$fP!x$9!wl0O!s+$P!s+$!#7C,1m!xF&?!s@$T!s+$!#6k-H!sF&!#aG-!#7;%?A!sT$V!s+$W!s+$XQ>kO2S?BO2S?CO2S?DO2S?EO2S?FO2S?GO2S?HO2S?IO2S?JO2S?KO2S?LO2S?MO2S?NO2S?O!xO4O!xO4O!xO-N!xF'M!xF'L!s/$OQ?K!s/$PQ?J!s/$QQ?I!x|$?Q?H!s8$TQ?G!s/$UQ?F!sA$@Q?E!s/$AQ?D!sA$VQ?C!s/$WQ?B!s/$XQ>kQ!}`B?P!xe-P!xe_!#AD+O!#AD:51fN!#@e&!s;/O!s;$Q!#@@,P!#@@,P!#@x/51fP!#@x'51Q!#@x-h!#@x,m!#@x8~Q5!~4$Q!#@x4m!sA$!#@x'?R!#@_/\!s_&SQ!s?2l!s?&T!s?$aQ1=Q?TO2Q?Sp+01C!tr$!#@x651O3S?!{//]!s:&!#>t-_!s:&!#>t-a!s:&!#WB-c!s:&!#>t-e!s:&!#>t,38!s:&!#>t,39!s:&!#>t-C!s:&!#>t,2F!s:&!#>t-j!s:&!#>t-l!s:&!#>t-n!s:&!#>t,3:!s:&!#>t,4p!s:&c!s:-r!s:&!'CJ,4t!s:&e!s:-v!s:&!&IK,4x!s:&!%l9-z!s:&!%u7-|!s:&!%u7-~!s:&!%u7,51!s:&!%u7,53!s:$!s7-4!s735!s736!s7%!$0G,?lO2S?mO2S?nO2S?oO2S?pO2S?qO2S?rO2S?sO2S?tO2S?uO2S?vO2S?wO2S?xO2S?yO2S?zO2S?{O2S?|O2S?}O2S?~O2S@0O2S@1O2S@2O2S@3O2S@!#TU3@4!#@{2~!#@{$@5!s6,UO3S@6Q@4Q@5Q5MQ?UQ@3!s/$VQ@2!s/$WQ@1!s/$XQ@0!s/$YQ?~!s/$ZQ?}!s/$[Q?|!s/$\Q?{!s/$]Q?z!s/$^Q?y!s/$_Q?x!s/$`Q?w!s/$aQ?v!s/$bQ?u!s/$cQ?t!s/$dQ?s!s/$eQ?r!s/$fQ?q!s/$gQ?p!s/$hQ?o!s/$iQ?n!s/$jQ?mQ5=Q?kQ?l!#A+%!~/$@7!#6,5@8O3!s$=S@9!#6L%@6Q!s2'fv!#6LS51!#A-,?Qfm!#3K2!#3=/@!zQ%@:!s@$V!s+$W!s+$!|S$!|E%!|7%!|%%!{s%!{e%!{W%!{I%?k!#A-$@;O2S@<O2S@=O2S@>O2S@?O2S@@O2S@AO2S@BO2S@CO2S@DO2S@EO2S@FO2S@G!yj4G!yj,@5!v8$G!yP-FQ5MQ@:Q@!#:m$VQ@D!s/$WQ@C!xN&@B!xN&@A!xN&@@!xN&@?!xN&@>!xN&@=!xN&@!#B0$jQ@;!xN&44Q!xC7!x+,H!x+-H!x+`!#A9-g!yf$fR!x39!ww0X!s+$Y!s+$!#7\,!#:9$3S@I!s@$]!s+$!#7+-H!sF&!$,/-!#7T%@K!sT$_!s+$`!s+$aQ?uO2S@LO2S@MO2S@NO2S@OO2S@PO2S@QO2S@RO2S@SO2S@TO2S@UO2S@VO2S@WO2S@XO2S@Y!xZ4Y!xZ4Y!xZ-X!xQ'W!xQ'V!s/$XQ@U!s/$YQ@T!s/$ZQ@SQ5MQ@IQ@R!s8$]Q@Q!s/$^Q@P!sA$JQ@O!s/$KQ@N!sA$_Q@M!s/$`Q@L!s/$aQ?uQ!}kCZ!xe-Z!xe_!#A9+Q!#A9144!#@o/hfR!#@7,R!#@o$n!,-b$000i2_2H!$?f$_f0O1n20!sB'!'8`%!+QE$!sF=1!sF31!sF~!sF~!sF~!sF~!sFo!s+$DQ5aeg01HE!&z$,5eQ5fQ5g!zZ'6!,5c-`2K!#FG$`i2a3U1!$[@$a!,5fDb2U!#:W$b!+vu>!sR%c2U!s~%c!sREd2U!&~D$d!sREe2M!u3%e!sRC!s+$\!sL7!,76&f3EPIpB212fi2g2T!+uQ$gi2h2T1!s2$hi2i2K!tk%ii2j2V!s2%j!vKEk3Hpc!s3$kf!,95F]!sLHX!uF=!tG'l2r!ts%l!sR?212Ei2m2K!+a8$mi2n3S1!vy%n!s_+!uT<o3S1!&5u$o!wzEp3S1!ta%p!sSEq3S1!tb%q!sSEr2S!t#%r!v\Ci2s3M1!+#u$s!sSEt2r!tS%t!vcEu2EB!s2$u!s+$Gi2v5HimgM!s5$vi2w2M!s2%w!sy$F!#7>'12W!'I@$!+ON0!sL$4i2x3R!v%&xi2y3R1!tm%yi2z2R!un%zi2{2R!sK%{i2|4regs!s4$|o").
Qed.
End RUN.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma wrap_run : forall regs m rom (v : Z),
  getr regs 12 = Z_to_bv 64 v -> 0 <= v < two64 ->
  exists r, msteps RSEGS (mkst regs ((waddr! AddrP.f_adler32) : word) m rom) (mkst r ((waddr! AddrP.f_adler32_z) : word) m rom)
    /\ getr r 12 = Z_to_bv 64 (v mod 2 ^ 32)
    /\ r = regupd (regupd regs 12 (Z_to_bv 64 (v * 2 ^ 32))) 12 (Z_to_bv 64 (v mod two32)).
Proof.
  intros regs m rom v R12 Hv.
  eexists. split; [|split].
  - stepz F_adler32_x0 D_adler32_x0. stepz F_adler32_x4 D_adler32_x4. stepz F_adler32_x8 D_adler32_x8. apply mst_refl.
  - gres. change (2 ^ 32) with two32. reflexivity.
  - reflexivity.
Qed.

Theorem p6_adler32 : P6_adler32_stmt.
Proof.
  intros regs m rom retw usp a adr v len R1 Hret R2 R10 R11 R12 Hv Hvl Ha Hadr Hnw Husp Hstk Hbelow Himg Hrd.
  destruct (wrap_run regs m rom v R12 Hv) as (r0 & M0 & S12 & Er0).
  assert (Hlen : 0 <= len) by (subst len; apply Z.mod_pos_bound; lia).
  rewrite Hvl in S12.
  assert (G : forall x : reg, x <> 12%bv -> getr r0 x = getr regs x).
  { intros x Hx. subst r0. rewrite !getr_other by (exact Hx). reflexivity. }
  destruct (adler32_z_run m rom retw usp a adr len Hret Ha Hadr Hlen Hnw Husp Hstk Hbelow Himg Hrd r0
              ltac:(rewrite G by (intros E; discriminate E); exact R1)
              ltac:(rewrite G by (intros E; discriminate E); exact R2)
              ltac:(rewrite G by (intros E; discriminate E); exact R10)
              ltac:(rewrite G by (intros E; discriminate E); exact R11) S12)
    as (r & m' & M & V & K & Fm).
  exists r, m'. split; [|split; [exact V | split; [|exact Fm]]].
  - eapply msteps_trans; [exact M0 | exact M].
  - intros x Hx. rewrite (K x Hx). apply G. intros ->. cbv in Hx. intuition discriminate.
Qed.

(* [comment removed for export] *)
End FXG.
