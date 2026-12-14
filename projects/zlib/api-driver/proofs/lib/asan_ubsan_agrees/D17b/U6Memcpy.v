(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
(*                (         ,              ): an unused Require Import of an old-image module was dropped here *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6MemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6MemcpyMIS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6MemcpyC1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6MemcpyC2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.U6MemcpyC3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_U6Memcpy () := KReplay.lz_vm "#$DzC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees5Hoare6ret_okI!t\+4Init5Logic2eq!t-^8PropExec4getrK!u@D!vU>1Z!vN/!tp-4True01C!t'@4BvWf!sIA7Z_to_bv!uce9u64_range!vq83and00C56Stdlib6ZArith6BinInt1Z2le!u|@!u`B;bv_unsigned!t2>t!sB<3powC!u-76eq_ind!uJ29Datatypes6option00C9!v`Z4D17b<U6MemcpyBase4mem!zW;x00I!wr[6CatSim6msteps00C:!|P[WorldMTgt_checksum_fuzzer_dsl!sQ%1M?loaded_segments!|_fmkst!sm\<Ref!w'%Lib5keeps!xa88!xa%_r!#3ha3at_!sib4at_0I!|#?!|a=3sub!sC<7sub_0_r!sG<6eq_dec!sF=modulo!zd26Specif7sumbool00!w#83no!x4j:runs_transK!|>;1!z6e6regupd!sofv_andiK!#5x;1K!~;j!#9,82eq!#9e-!#4z92!u_\7WalkTac?step!ua$_at_pc!#5s`CU6_code_2a000_2b000;W_m!xt$_x0!t+vF!t+,!#8I;4!{I%K!sFA2!tlvD!tl7!#C<50!#;|@5bv_eq!{<iddi!yLd>!yL$beq_tk!yK~!yK$4!yK~!t+y!xc,4!#<8ec_eq!zxB1!#8K;4lan!#BF<3ad!sC>eqb!#9k>b_eqC4!sF&9micromega9SatDivModCZ_mod_nonneg!s,&!sw<>pow_pos!sN&!#B27!#Gq$!#<6<:pow!t6C7div_mo!um>mul!sC=div!sC<=mod!u9$bou!w;>!sM$neg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!y<=list02I!wt5:ZM!s1';!tv%!zc$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#NGA!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!v;8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eK!#OO>4uni!t\?4kind!x+8!t|37!sJF4K!uHL1!{=>5PExpr!sI8!st13Op2!y9?!us$!t8F2!sIE3!sIE5!t~I5!vgF!sJG3!t=I3!yQ<8B!sq&!sH6!}F-CZ!sT$Checker_sound!sXA=!sX0!sR6!|6&4f!zy5!#:|$5False!#WEo6land_3!#Cu\StepTac6u_Z2bv!x}E7!u3ou_an!#F&^SeqExec9getr_zero!#FucA!sq$!#Pq$s_miss!#43<prod!#K9>!sF$1!tad@!ta0hit!#PBC!#Sle4btgt!#Kx@9bv_!#`t%!#QYid!#QY|=!#K4+11!#J0u=F!t-~000=D!t-0!xNd8!#P5$_0!w1~_x118!w1~!t-{!w1/8!#SOjne_f!{A~!{A'c!w6~!t-{!w6/c!#_Zj1!#c[h9keeps_!#bO^!#dS0!sv%refl!swi?not_in_regs_dec!s|i;callee_keptC;!x`_8!#>/&3FXG3ALL9al_finish!tyj!vp%trans!}cn!#^4$!#Vb;eqb_neq!#wwAbv_wrap!v`r7mis_run!#tD8or!#NeG6!#aXmf!#g}~!~w$8!#aX~!t+x!#5'+8!#G{D!#>ou<!#e5,!t,wF!t,~00<!#e7,4!|Mr5j_run!#c~<to_na!$$+=minI!#[|?!#W}6;ZifyClasses7rew_iff!tQ=of!tQBax!t2B5mkrel!#x@77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!vr%_eq!tC>9is!#fYB8min_sp!#{Q=8max!sH$!#VEC!#aW%5!sOK7!#57~xc!#57~!t+xD!t+~!#4l-10!#4l~!t,yD!t,~!v;1!#8%~!t,z!v;-!#R#\!$0a$7at!#{4$!#B?qhl_loop!#D,<add!$1$6!#4|$Z2Nat2i!#Xe]CatExec6wbytes!wJa!#_X0memk_n".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.U6MemcpyBase OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.U6MemcpyMIS.U6MemcpyAL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.U6MemcpyMIS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.U6MemcpyC1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.U6MemcpyC2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.U6MemcpyC3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.U6_code_2a000_2b000   .
Import ListNotations.
Open Scope bv_scope.

(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section ALL.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Variable rom : word -> option byte.
  Hypothesis HOK : mcH mem0 dst src n bs.

  #[local] Notation MK := (memk mem0 dst bs).
  #[local] Notation SB := (sb_ bs).
  #[local] Notation B := (b_ bs).
  Let Hn0 : (0 <= n < 2 ^ 64)%Z := Hn _ _ _ _ _ HOK.
  Let Hnws : (bv_unsigned src + n < 2 ^ 64)%Z := Hnws _ _ _ _ _ HOK.
  Let Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z := Hnwd _ _ _ _ _ HOK.

  (* [comment removed for export] *)
  Ltac mlw F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lw _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  (* [comment removed for export] *)
  Ltac mk_at kk := match goal with |- msteps _ (mkst _ _ (MK ?a) _) _ =>
                     first [constr_eq a kk | replace (MK a) with (MK kk) by (f_equal; lia)] end.
  Ltac msw F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sw _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
  Ltac msb F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].

  (* [comment removed for export] *)
  Ltac cond :=
    rwH; unfold c_eq, c_ltu, bv_eqb, bv_ltu; rewrite ?u_andi by lia; imm_norm; unorm;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge];
    rewrite ?land_3 by lia; lia.
  Ltac mk_eq := match goal with |- context [mkst _ _ (MK ?a) _] =>
                  match goal with |- msteps _ _ (mkst _ _ (MK ?b) _) => replace (MK a) with (MK b) by (f_equal; lia) end end.

  Ltac post := repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity; try solve_keeps.
  (* [comment removed for export] *)
  Ltac conda := rwH; unfold at_; cond.

  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma al_finish : forall regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    (0 <= k <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrU.f_memcpy + 0x120)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k Hret H1 H11 H13 H12 Hk.
    set (m := ((n - k) mod 16)%Z).
    pose proof (Z.mod_pos_bound (n - k) 16 ltac:(lia)) as Hm16.
    destruct (bits_lt32 m ltac:(lia)) as (B16 & B8 & B4 & B2 & B1 & Bsum).
    assert (0 <= Z.land m 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    assert (0 <= Z.land m 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 1)%Z by (apply Z.land_nonneg; lia).
    assert (Hl16 : Z.land m 16 = 0%Z) by (destruct B16 as [E|E]; [exact E|exfalso; lia]).
    eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x15c)) : word) (MK (n - m)) rom)
             (fun r => getr r 1 = ret /\ getr r 11 = at_ src (n - m) /\ getr r 13 = at_ dst (n - m) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
    { destruct (al16_run _ _ _ _ _ rom HOK regs ret k H1 H11 H13 H12 Hk) as (r & R & P). exists r.
      subst m. split; [exact R|]. decompose [and] P. repeat split; try assumption. }
    cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
    eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x17c)) : word) (MK (n - m + Z.land m 8)) rom)
             (fun r => getr r 1 = ret /\ getr r 11 = at_ src (n - m + Z.land m 8) /\ getr r 13 = at_ dst (n - m + Z.land m 8) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
    { destruct (al8_run _ _ _ _ _ rom HOK r2 ret (n - m) m (Z.land m 8) S1 S11 S13 S12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r & R & P).
      exists r. split; [exact R|]. decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption. }
    cbv beta. intros r3 (T1 & T11 & T13 & T12 & K3).
    eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x3c0)) : word) (MK (n - m + Z.land m 8 + Z.land m 4)) rom)
             (fun r => getr r 1 = ret /\ getr r 11 = at_ src (n - m + Z.land m 8 + Z.land m 4) /\ getr r 13 = at_ dst (n - m + Z.land m 8 + Z.land m 4) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
    { destruct (al4_run _ _ _ _ _ rom HOK r3 ret (n - m + Z.land m 8) m T1 T11 T13 T12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r & R & P).
      exists r. split; [exact R|]. decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption. }
    cbv beta. intros r4 (U1 & U11 & U13 & U12 & K4).
    destruct (t2_run _ _ _ _ _ rom HOK r4 ret (n - m + Z.land m 8 + Z.land m 4) m Hret U1 U11 U13 U12 ltac:(lia) B2 B1 ltac:(lia) ltac:(lia)) as (r & R & P).
    exists r. split; [exact R | eapply keeps_trans; eassumption].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma mis_run : forall regs (ret : word) k q,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    getr regs 15 = Z_to_bv 64 q -> (q = 1 \/ q = 2 \/ q = 3)%Z ->
    (0 <= k <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrU.f_memcpy + 0x50)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k q Hret H1 H11 H13 H12 H15 Hq Hk.
    destruct (Z.lt_ge_cases (n - k) 32) as [Hsmall|Hbig].
    - (* [comment removed for export] *)
      destruct (bits_lt32 (n - k) ltac:(lia)) as (B16 & B8 & B4 & B2 & B1 & Bsum).
      assert (0 <= Z.land (n - k) 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land (n - k) 4)%Z by (apply Z.land_nonneg; lia).
      assert (0 <= Z.land (n - k) 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land (n - k) 1)%Z by (apply Z.land_nonneg; lia).
      assert (0 <= Z.land (n - k) 16)%Z by (apply Z.land_nonneg; lia).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x58)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x50 D_memcpy_x50.                        (* [comment removed for export] *)
          stepb_ft F_memcpy_x54 D_memcpy_x54 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        set (m := (n - k)%Z) in *.
        eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 16 + Z.land m 8 + Z.land m 4)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + Z.land m 16 + Z.land m 8 + Z.land m 4)
                           /\ getr r 13 = at_ dst (k + Z.land m 16 + Z.land m 8 + Z.land m 4) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (t16_run _ _ _ _ _ rom HOK r1 ret k m R1 R11 R13 R12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (t2_run _ _ _ _ _ rom HOK r2 ret (k + Z.land m 16 + Z.land m 8 + Z.land m 4)%Z m Hret S1 S11 S13 S12
                      ltac:(lia) B2 B1 ltac:(lia) ltac:(lia)) as (r3 & RUN & K3).
          exists r3. split; [exact RUN | eapply keeps_trans; eassumption].
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x74)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k)
                         /\ getr r 15 = Z_to_bv 64 q /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x50 D_memcpy_x50.                        (* [comment removed for export] *)
          stepb_tk F_memcpy_x54 D_memcpy_x54 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R15 & K1).
        assert (CASE : exists regs' m,
          msteps RSEGS (mkst r1 ((waddr! (AddrU.f_memcpy + 0x74)) : word) (MK k) rom)
                       (mkst regs' ((waddr! (AddrU.f_memcpy + 0x3c0)) : word) (MK (n - (Z.land m 2 + Z.land m 1))) rom)
          /\ (0 <= m < 32)%Z
          /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (n - (Z.land m 2 + Z.land m 1))
          /\ getr regs' 13 = at_ dst (n - (Z.land m 2 + Z.land m 1))
          /\ getr regs' 12 = Z_to_bv 64 m /\ keeps r1 regs').
        { destruct Hq as [-> | [-> | ->]].
          - apply (c1_run _ _ _ _ _ rom HOK r1 ret k); try assumption; lia.
          - apply (c2_run _ _ _ _ _ rom HOK r1 ret k); try assumption; lia.
          - apply (c3_run _ _ _ _ _ rom HOK r1 ret k); try assumption; lia. }
        destruct CASE as (r2 & m & RUN & Hm & S1 & S11 & S13 & S12 & K2).
        destruct (bits_lt32 m Hm) as (B16 & B8 & B4 & B2 & B1 & Bsum).
        assert (0 <= Z.land m 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 1)%Z by (apply Z.land_nonneg; lia).
        destruct (t2_run _ _ _ _ _ rom HOK r2 ret (n - (Z.land m 2 + Z.land m 1))%Z m Hret S1 S11 S13 S12
                    ltac:(lia) B2 B1 ltac:(lia) ltac:(lia)) as (r3 & RUN3 & K3).
        exists r3. split; [eapply msteps_trans; [exact RUN | exact RUN3] |].
        eapply keeps_trans; [| exact K3]. eapply keeps_trans; eassumption.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma j_run : forall regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    (0 <= k <= n)%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrU.f_memcpy + 0x48)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k Hret H1 H11 H13 H12 Hk.
    pose proof (u64_range dst).
    set (q := ((bv_unsigned dst + k) mod 4)%Z).
    pose proof (Z.mod_pos_bound (bv_unsigned dst + k) 4 ltac:(lia)) as Hq4.
    destruct (Z.eq_dec q 0) as [Hq0|Hq0].
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x120)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x48 D_memcpy_x48.                        (* [comment removed for export] *)
          stepb_tk F_memcpy_x4c D_memcpy_x4c ltac:(conda).        (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (al_finish r1 ret k Hret R1 R11 R13 R12 Hk) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x50)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k)
                         /\ getr r 15 = Z_to_bv 64 q /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x48 D_memcpy_x48.
          stepb_ft F_memcpy_x4c D_memcpy_x4c ltac:(conda).        (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post. unfold v_andi, at_. subst q. rewrite <- land_3 by lia. unorm.
          change (bv_wrap 64 3) with 3%Z. reflexivity.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R15 & K1).
        destruct (mis_run r1 ret k q Hret R1 R11 R13 R12 R15 ltac:(lia) Hk) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma hl_loop : forall (i : nat) regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    getr regs 14 = at_ src (k + 1) -> getr regs 15 = Z_to_bv 64 1 ->
    (0 <= k)%Z -> (k < n)%Z -> ((bv_unsigned src + k) mod 4 <> 0)%Z ->
    (Z.of_nat i + 1 = Z.min (n - k) (4 - (bv_unsigned src + k) mod 4))%Z ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! (AddrU.f_memcpy + 0x18)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H13 H12 H14 H15 Hk Hkn Hal Hi.
    - (* [comment removed for export] *)
      pose proof (u64_range src).
      destruct (Z.eq_dec ((bv_unsigned src + (k + 1)) mod 4) 0) as [Hz|Hz].
      + eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x48)) : word) (MK (k + 1)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 1) /\ getr r 13 = at_ dst (k + 1) /\ getr r 12 = Z_to_bv 64 (n - (k + 1)) /\ keeps regs r)).
        * eexists. split.
          -- mlbu F_memcpy_x18 D_memcpy_x18 k.                    (* [comment removed for export] *)
             stepn F_memcpy_x1c D_memcpy_x1c.                    (* [comment removed for export] *)
             stepn F_memcpy_x20 D_memcpy_x20.                    (* [comment removed for export] *)
             stepn F_memcpy_x24 D_memcpy_x24.                    (* [comment removed for export] *)
             msb F_memcpy_x28 D_memcpy_x28 k ltac:(apply sb_val_plain).   (* [comment removed for export] *)
             stepn F_memcpy_x2c D_memcpy_x2c.                    (* [comment removed for export] *)
             stepn F_memcpy_x30 D_memcpy_x30.                    (* [comment removed for export] *)
             stepb_tk F_memcpy_x34 D_memcpy_x34 ltac:(conda).    (* [comment removed for export] *)
             apply mst_refl.
          -- cbv beta. post. unfold v_addi. unorm. f_equal. lia.
        * cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
          destruct (j_run r1 ret (k + 1)%Z Hret R1 R11 R13 R12 ltac:(lia)) as (r2 & RUN & K2).
          exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
      + eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x48)) : word) (MK (k + 1)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 1) /\ getr r 13 = at_ dst (k + 1) /\ getr r 12 = Z_to_bv 64 (n - (k + 1)) /\ keeps regs r)).
        * eexists. split.
          -- mlbu F_memcpy_x18 D_memcpy_x18 k.
             stepn F_memcpy_x1c D_memcpy_x1c.
             stepn F_memcpy_x20 D_memcpy_x20.
             stepn F_memcpy_x24 D_memcpy_x24.
             msb F_memcpy_x28 D_memcpy_x28 k ltac:(apply sb_val_plain).
             stepn F_memcpy_x2c D_memcpy_x2c.
             stepn F_memcpy_x30 D_memcpy_x30.
             stepb_ft F_memcpy_x34 D_memcpy_x34 ltac:(conda).    (* [comment removed for export] *)
             stepn F_memcpy_x38 D_memcpy_x38.                    (* [comment removed for export] *)
             stepb_ft F_memcpy_x3c D_memcpy_x3c ltac:(cond).     (* [comment removed for export] *)
             stepn F_memcpy_x40 D_memcpy_x40.                    (* [comment removed for export] *)
             apply mst_refl.
          -- cbv beta. post. unfold v_addi. unorm. f_equal. lia.
        * cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
          destruct (j_run r1 ret (k + 1)%Z Hret R1 R11 R13 R12 ltac:(lia)) as (r2 & RUN & K2).
          exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
    - (* [comment removed for export] *)
      pose proof (u64_range src).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrU.f_memcpy + 0x18)) : word) (MK (k + 1)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 1) /\ getr r 13 = at_ dst (k + 1) /\ getr r 12 = Z_to_bv 64 (n - (k + 1))
                         /\ getr r 14 = at_ src (k + 1 + 1) /\ getr r 15 = Z_to_bv 64 1 /\ keeps regs r)).
      + eexists. split.
        * mlbu F_memcpy_x18 D_memcpy_x18 k.
          stepn F_memcpy_x1c D_memcpy_x1c.
          stepn F_memcpy_x20 D_memcpy_x20.
          stepn F_memcpy_x24 D_memcpy_x24.
          msb F_memcpy_x28 D_memcpy_x28 k ltac:(apply sb_val_plain).
          stepn F_memcpy_x2c D_memcpy_x2c.
          stepn F_memcpy_x30 D_memcpy_x30.
          stepb_ft F_memcpy_x34 D_memcpy_x34 ltac:(conda).       (* [comment removed for export] *)
          stepn F_memcpy_x38 D_memcpy_x38.                       (* [comment removed for export] *)
          stepb_tk F_memcpy_x3c D_memcpy_x3c ltac:(cond).        (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post. unfold v_addi. unorm. f_equal. lia.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R14 & R15 & K1).
        destruct (IH r1 ret (k + 1)%Z Hret R1 R11 R13 R12 R14 R15 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Theorem ref_memcpy : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 n ->
    exists regs',
      msteps RSEGS (mkst regs ((waddr! AddrU.f_memcpy) : word) mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
      /\ keeps regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U6Memcpy ()) [] "#-+Op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1!s4%9O1S1:O1S1;O2S1<Q1;g003Lf0O1g004RS1=!s:%4lS1>f2g0063S1?Q!t>$6VS1@!t%$g0074S1Ag007PS1BQ15Q!sA&O2dO3O2f1O3Q!st$Q1>f3Q!sj$!sJ$2Q!u8%CO1S1DQ1AQ!sf&D!sa$S1EO2p,3dst!sh/4!sh-1!sh$O1S1F!se-F!se&G!se$src!se/5!tO12!sk$!vB&HO1S1IO1S1J!su-J!su&KO2g0083S1LQ1:p,1nO2O3g008YS1M!t8&1g009eS1Ng00:@S1Og00:\S1Pg00;:S1Q!sa$!sQ$2S1RO2S1Sg00;dS1TQ1Rg00<@!tj'!td&U!s6$!wx$VO2S1WO2S1XO2Q!tC$dstO1Q1NQ1OQ1PQ!t/'dstO2S1YO2S1ZQ1TQ1YQ!s`%[!u=$<]S1\!xP%=9S1]Q!yV&!y8+^pB1000S1_g00=[S1`p,4mem0!t'%p,2bs!uz$4S1aQ!sL$>kS1bQ1<!s%$Ng00?ES1cg00@NS1dg00B=S1ep,2fxf:!wM$:!wM1!s%2!s>/!s/%I!tl%O1S1fO1S1g!s6'!s$/Q1AO3S1h!t~,romO5Q!tI'0f9f1!s<'!x/$CDS1if:f0O2O2i205regs'pB0120O2i211o!s3$1g00DPS1jQ1;!x3%!yk$!yq'9!yq'F!tQ&kO2f0O3i221b!sg$2f3g00DnS1l!sf'PO2S1mg00F1S1n!y\'O6!s},8Q1GO2Q1mO3Q1jg00G5S1op,1nQ1o!sM,:!tL'J!tL&pO2Q!zi$f0O2S1qO3i231z!tW$3!tW$GSS1r!so%!tU$sg00H0S1t!xG$!tS09Q1K!sv'Q1sO2S1u!vZ$HQS1vg00I1S1wQ1R!x@$7O1S1xO2S1y!t%$g00IQS1z!sv$oQ!s<%3S1{g00J1S1|Q1{O1S1}O2Q1zQ1{Q1}Q!yb-Q1cQ1d!x0+=Q1hQ!zO7Q1PO4S1~!xb6<Q1`Q!s@$!z|22!y8+O3Q1if=!xu%!xl'f0!t]$vQ1w!|R$xO2S21!uL$Q!uG+!s7%3S22Q1|Q22O1S23!sG%22Q23!uB>@!uB$!u$+S24!u'-?Q!tl3@!tl1S25f0Q22g00JJS26Q1dQ24!t7$!sk'!|w=!#8t-1Q1f!|S/S27O1S28!s6,9!ym%2:!t|0;i241r!t]$4!uV'!yJ'0!#6i,3!}N'2<O2S2=f@O3S2>!sV3k!{O&S2?!sq<1Q1HO1S2@O1S2A!s|&BO2Q!|c$dst!{4%2CO3S2D!sm3!{|$uO3S2EQ1ifA!|'$2FO2!s$%S2G!uC%S2H!ve0f@!wR-i252r!wK%5S2I!w_$O1g00K[S2J!xY;A!xY3KQ2;O3Q2GO2i262r1!sx$6g00L5S2LQ!s%$f@Q2Bg00M>S2MQ1>f@!vE$S2N!v+'!#8v$2OO2S2!zD$QQ2B!sP&!vT%D!vD&RO2S2SO3S2T!vo11!so/UO1S2VO1S2W!s^&XQ2MQ2SQ!t2%YO3S2Zg00NGS2[!u[&!zv,Q2ZQ!y<2\O3!wN/!sH$!xv$]f?O3S2^!sD3!uX%_!xz&`!sc4BO2S2aQ!xR%b!sd4pO2S2c!xV&d!we$Q2ZO2S2eO2S2fO2S2gO2S2hO2S2ig00NbS2j!u>3L!v`+!y~$!#>O%2A!#>O$2kQ2PO3!|n4!s%51Q!#:H$S2l!s,%mO1S2nO1S2o!|o,p!t1':Q2p!t1&q!ve0rQ2\g00OkS2sQ1]Q1;O1S2tg00PES2u!s6$O2S2vg00PgS2w!u>%1d!#3l0g00R8S2xQ2kQ1G!u6$0Q1IO1S2yQ2O!tU&!s2$!tU&zQ2PQ2qg00SVS2{Q2sg00U4S2|g00UTS2}O2S2~g00V4S30Q2~Q2sQ1;Q2!#8K$WRS31Q16f0O!s,$1!#@A%=Q16f2O1f1f0!#C'%oQ1Qf3f2O2!s/%1O2O3S32!#?u$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$3!#@M%33Q32!sB&4O1!t$$!sB&g00X0f2!tJ%f0n20010!s#$12!s-%0i272b!~F%7i282b!}X%8i291n!s1$9S34Q!uR433pB1127!s+$8!s+$9S35f0Q1:g00XTS36!wX$xO2S37!yY&!xp$O3S38!v\$o!xu$!uh+Q1:Q37!uj$!s1$8O2O3dO4S39i2:2H2pB212:OBS3:Q!{2%!{/+QQ38!y`/3;!sB/!{#827O1S3<!z]+3=!z],3=!y-%3>!s{0?Q2\Q!z;$Y]S3@!z;'!tM2g00ZmS3A!z<$!#42$P!#H<,P!t%&B!zV&2@O1S3C!|n41!#F&'!to'!#J`&3CQ3!#J`%3EQ3>g00\KS3FQ!z_$]iS3GQ1j!z\%!#CF%!{-$_GS3Hf0Q1>Q2LfAQ2BQ!#6o$A!#:6$2OO2S3IO3S3J!u0/O3S3KO2O2S3Lg00`NS3MO3!#Cv$S3N!t:&1>f@Q3KO2S3O!tD+Q3HQ3If0O2S3PQ!s]/Q!s]'!#BO$PO2S3RQ!s=,m!sj02Mf0!tn&SQ3RO2S3T!su0U!s^$og00`nS3V!yZ&!t'$g00aLS3WQ1R!t6&XO2S3YO2S3Z!s{&[!#E@%!vF$aiS3\f0!zF'!t<$]O2S3^!tA,3S3_!tA%Q3X!sc+Q3\Q3V!ty&Q!s[%`!s[0a!s[&1P!s[2Q3X!tZ&b!vM%c!s^0d!sU$o!#3[%!s[$!~6$2S3e!sO$!|U%!~y%S3f!#3T-!~_%S3g!sa,2f1O2S3h!t2&!#3P$iQ3f!sI,3f!x`$j!sI-g00bF!tE%!#3U:;1m!u%$;!#3C&k!u/&3ipB1!s>$!#32$lf0Q3b!u~$!v/%w!vg$xO2S3m!v:&1of0!#EN$3n!v#'og00bfS3p!sU,q!#P%%!xF%r!#P7&!sB$s!sB'mO2S3t!u>%!ug'uQ3p!#Fr'3vQ1ZQ!sW+2!v?$w!sW1x!sW$R!sW&yQ1S!sW,1yO2S3z!sW1{g00cWQ1UQ1VO2S3|Q1T!sS$UO2!s^'VO2!s<'WO2S3}!si1~!sN'UO2S40g00d?S41g00d[!t#%!#8\$!wF%<2Ha!vI$<S42Q40Q41!sf'WO2!t$+!sF$3g00e?S44!vi+45Q1|!#77&x!wA%46O1S47!s<&3XQ3Wg00e`S48Q1xg00f=S49!si,:O2!w4$!yn+4;g00fZS4<!sK,=!uh'!s4$>Q1NQ3tQ1TQ3m!s:$!ty'S4?g00gAS4@!sc,A!sc$!tm$2S4B!{z$!s7$3m!vt%3m!sB$!sk,Cg00ghS4D!sk,EQ4!#Od$oQ4:!u`$!sS'Fg00hNS4G!sS,H!sS,3mQ3X!sS,I!sd$!s=$1oQ44!y4+4JQ!vS+1RQ3WQ!vN$Q49!sI,KO2!yM$!su,LQ4<!sF,MQ!v9&z!uW$y!v9&S4N!sV'OQ4@!sV,PQ!v+/1y!yz&y!v+2QQ4D!s[,R!v#-K!v#0SQ4G!sN,T!sN,1yQ1R!sN,U!s_$!s=%!uz%!|a&4V!uz-Y!uz1!sI'WO2!|z$!su,X!uz$!sF'Y!uz'wQ1TQ21!uz+Z!sV'[!uz$!sV'\!uz021!uz%!#R/%!uz,]!uz$!s['^!uz-W!uz0_!uz$!sN'`!sN,21Q1Y!sN,a!s_$!s=%!#7L$ZQ1[!#4s%?!|X&bfS!s>'NQ1SQ1X!sG&C!sG&cfX!s>%p,3Hn0!sM$OQ1P!#_r$S4dQ1T!#Wu$WO2S4eO2S4fQ1NQ4dQ4e!ss&H!ss&gf0!s>%fUf:O1!#4X'f>!u},hfUf7!sB/F!sB,i!#@]$fiO1Q1^p-0Q!#9y%!s%&g00i4S4jg00iTS4kg00j@S4lg00jlS4m!sI%kUS4n!s1%l>!s-&_!#dm%S4og00m=S4p!s@%mfS4qQ!s%1g00nES4rO1O1S4sO1S4tO1S4uO1S4vO1S4wO2S4xO3Q!tB$Q!ss$Q4vO2S4y!s:1uO2S4zQ!t_$Q4!s=+sO2S4{O3S4|O3O3O3Q4l!s_1qQ4wO1S4}O2S4~!sB'!sm+yO3S50!sY1tO2!sd-r!uf$51O3S52O3O3g00ndS5!u''51!sS'rO2S54!sG$oPS55O2S56O2O2g010<S57Q4kO1O3g010\S58!s5$g011<S59!sq$!s+,g011ZS5:Q1of!so$;f5g0128S5<Q1oO1O4f2Q!s2,1!sc'!sX$3O2S5=f5!s5&4O2S5>O4O4g012VS5?!s]$g0134S5@g013XS5A!s;'4CS5Bg014bS5CQ5Cg015BS5DQ5@Q!sL&Q5BQ!sB$Q5Dg015bS5E!sB:6FS5F!sB;jS5G!ud%7US5HQ1o!}f%5Ig0188S5JQ!s<&PO2S5K!u8$8_S5LO7O6S5MQ2uQ5CO1Q!t29Q!t,'9?S5N!so$!#i4%2S5OQ5Jg019bS5P!sL%:ES5Q!ve$IQ!sU&8O2S5RO3!s6'!vj$SO3O4Q!tS$8S5T!tS,!v?8!s=<!u%>Q5Kg01:hS5UQ5I!t;&S5V!t9'g01;OS5W!vw:<3S5X!sB7f!vU$Y!tJB!ua%!y\$ZQ!tP1[O7O8!ug[!wuIQ!wU$Q5OQ5KO3S5\Q5J!s:'!wd12UO2S5]O3S5^Q5Z!w\0_!w\|<WS5`Q5\!t;&!t6D!swAQ5`!v~/a!vAJ!s^%Z!s^+bO8S5cO8S5d!t_aS!w4$K!t#+e!uVgO!su+f!uVJZ!tU2gO8O8S5hO8!s$%g01=>!sg,DO2S5ig01=`S5jf0f2Q2sQ2|Q3MO2S5k!#M4$g01>Rf0f2O2Q3MO3dg01?>!{S$Pf1O3S5lO4S5mi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#Yx$@i2A4__x!#Z:$Ai2B4__x!#Ou$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__p!sl%E!#=L4Q46g01?]S5n!#>#%5!#N&&2!#C$'f5O2f3!#Bs+!#Bb$f7Q1Tf2!#6Z%p!#>h&Q!sg'Q3Wf4!#6b%q!sr,6O2S5r!#9D$s!#Ah'5t!#K^%5qO2!#?f+5O2S5u!sJ%!t,&!tk%6!#@d$5v!sO&!s|$wQ5v!sR/!s+>12@!s+$A!s+$B!s+$C!s+$D!s+$Ef0!t$&OO2S5xfIfPfHQ1RfOfNfTfUfZf_f:O<i2F7__arith!w~$Fi2G3rom!s3$Gi2H7__sat15!s7$Hi2I!s7&6!s7$Ii2J3H2!x8%Ji2K3H2!xS%K!#S`$!#S^/!s/&i2L1a!se$Li2M3H2!xM%Mi2N1H!s1$N!sc?O3H20!sM$Oi2P2H!s2%P!sY=!t9$6i2Q2q1!s2$Qi2R3H19!s3$Ri2S3H18!s3$Si2T3H17!s3$Ti2U3H!u`&Ui2V3H!u~&Vi2W2r!t#%Wi2X2q!s2%Xi2Y3H14!s3$Yi2Z3H13!s3$Zi2[2H!t@%[i2\2H!t?%\i2]2H!t>%]!s+$4i2^1q!s1$^i2_2H!tN%_i2`2H!tM%`i2a2H!t4%ai2b2H!t3%b!s+$:i2c!wk&!s=%ci2d!s7&!sZ%d!s+$H!s+$Ii2e!sC&!tT%eQ3bg01@:S5yQ3XQ3vQ3xQ3yQ3{Q3|Q3~Q42Q43Q4JQ4LQ4MQ4OQ4PQ4QQ4RQ4SQ4TQ!#MZ2VQ4XQ4YQ4[Q4\Q4]Q4^Q4_Q4`Q!#K0:3rfK!#J{23rfP!#Jn/!#JK-3r!#J>'Nf:O1Q4hfNf7O1Q!#Ip'aO1Q1^Q1oQ!#EL%Q!#EE%!#D@%1O2S5zQ!#D7%!#8$;b!#:'OP!#7_&KO3S5{!#<z'Q5iQ5!|t%=!s+$>!s+$?!#6,$S5|!v,$!}x$0O2S5}!#3f%3Wf!#Oc$S5~!#XP/@S60f0Q1Rf:O!#h&$FS6!{U%G!x]/!t/$S!s+$T!|ABL!sL$U!}HC!sF$V!};HW!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!{l&!s+$^!s+$_!s+$`!s+$!#3>$!{O&!s+$c!s+$!{90O2S62O6O!{e%:Q3]g01ALS63Q1P!xl5!#JO$!xg,!xEF!#<r'64!x8;!#]?&PO2S65f!uw%F!|Q0!tXdUg01BT!s4$!#J0$UO2S66Q1:O3S67!#Bk&!tp;3}!te'i2f6!~c$!s6%fi2g!s6%!yX%gO3S68O6Q3ZQ63!~t~!~tDJ!~t6O!~t_`!~t%!|9~!|9~!|9e!x7~!x7>1TQ3X!#[=$69!xB569!xB>69!xBK!#886!#8-D!#HPBUQ!|g+S6:!#8[I{!s^0!#8MC6;!vM$Tf0!vC&<Q1TQ5~!#im2@S6=!#8C$9O2S6!sk%F!s+$!#8C~!#8C~!#8C\3S6?O6!#u>%2MQ3Y!#t1$6@O2S6Ag01C7S6B!s>%!#7-PW!#OK[H!{d$!tU$C!#75'!s^?6C!yA1!#7d<!#d}&!#wE$1TQ2O!y6$O2!#7|&!s+$!#No$gS6DO3S6E!$=|$!#y~$6@!#x^$6FQ3MO3S6Ge!sC,2MQ1m!u1&H!sN&I!sN&JeQ2Nf7O6Q3Og01DIS6Kf@!$?%$>Q2Q!#|$$6Lg01ETS6Mf@Q4jg01FgQ16Q15O1S6NQ1;O2S6Og01GGS6PQ!s9$Q2BQ2PO4Q57Q6OO1S6QO3S6RQ3KQ2vO4S6S!t4+2BO2S6Tg01GgS6Uf@Q6R!sf%!$-Q%2tg01I9S6V!$-\&O2O6S6WO6Q34Q!$'i'1I[S6XQ38g01JbS6YQ3CQ1?!$$&$Q1AO3O2O2S6Z!$&[%3=!$#/$6[!$+%%3=!$+%16Z!$+%'6[!$+%%!z~%S6\O@!$'x46[!$&{-6]!$4E,!ua$kQ2SO3S6^!$=w5!$'~,6_!$'~+6_!$&5$6`!t%0a!$'~&1KJS6b!$'~-!tS-g01L[Q2kQ1EQ1?Q2yQ!$'~'!s2$!t%&cQ2SQ6`g01N;Q2~g01O[Q2~!$'8&S!$%-%1;Q36f0Q6Y!sd$!sv,!vx'd!$'@$2!y}$e!#~h%2!sm5f0Q!sE-!$3|%SO2Q36!sM$PO2g01Q;S6fQ2S!zP-2RO2Q!zH$6RQ2R!yb$O6S6g!xw-Q36!uy$xO2S6h!w/&!vp$O3S6i!xZ&6_!xZ3h!xZ,i!xZ0OBS6j!xZ3TQ6i!wW0k!xZ0!$=A&2W!$9z,W!w5&lQ2Y!$9z7!$CA,6m!xq-m!s_&n!t@0o!xq%Q!$9%+!te2g01RFQ6lQ1EQ2zQ2YQ6ng01Sf!xR%UF!xR92M!xR22O!xR+Q2MQ6e!#3W%p!x13YO2!wo$T!wo-4jQ6OQ!~w0SO4Q6RO3S6q!x3,!x03i!x0&r!x0'm!x0&s!x0'm!x03r!x0,s!x04t!x03ZQ6s!vn0u!sB/!$8+%9!$=v,9!wL&v!s\-!}<+Vf!wK,!t$0g01X6S6wQ6lQ!$5w$!$5o/!$S,'!$SB,2V!$5{-!y%,x!$6'+6x!t[&yQ6vg01YVS6z!xE%[6S6{!xE'Y!$3y-!$5~&Q2LQ3JQ2B!}<$Q2XQ6pO3Q!$5g%6|!$44,!sn&!$5U16pf0O2S6}!$4^-6!yb'3RQ!s2'!$IR%!$4y&Q3VQ1!#=g%70Q!$3u'!$3@170!t,$71!$35,Q3kQ3lf0Q70Q!$0o'21Q3o!#F{<!#FQK!#GML!#|418!#a8$72!#X74!sG%<!sG&3!#XD=!sP%A!sP&4!#G?1!#be'E!#{M'75!#GR%!sB+?!sB,6!#XwD!#GeDc!#j9Cg!sH,gO8!#G2B!xj$!t{'1O2S77!t~'8!uv&!$T<%79!s6&2!s6&:!#dc4f0fHf3fTO3S7;!#A[,!#O^~!#O^~!#O^\70Q5yQ1Y!#Og~!#Og=Z!{]6Z!{P?Z!#`n^!#`dOb!zQG5}Q!zG'!yp'Q1Y!$,c$212FS7<!s/$!#_b~!#_b~!#_b^7=!#_b/Q68!#NU,!#7~%!#7o$>O2S7?Q6B!s<+Q6DO3S7@!#Km-7>!#KE$7AQ3MO3eQ2Sf<O6Q3OQ!#K=/Z!#K=$7B!#>}8XQ2YO4Q6qO3S7C!#Jn'7D!se+2XO2S7EQ6Uf@Q7C!sY%!#Ji'Q!#Jd%Y!#Jd%7F!#?a4s!#?a$7GQ2:!$O<&9!#?S17G!#?S'2:!#?S0@g01\VS7HQ1dQ2\O2O7!s$'Q2[Q2^Q2h!$J1&>f@!$YL$7I!#GD,f@!#<D'7J!sQ%f?Q7J!#BF$f?O2Q7If=O6S7KQ2]!vH%7CQ2<!#G8&7L!t9$`Q2g!#>I&N!t/-Q1m!t0,M!t['mQ7M!#CQ%1mO2S7N!#P/%S7OQ2_!t5+1k!t5+P!t5$bQ2f!#I\72C!t5,Q!#>Q/!s52!sZ'!s5%f0!#E00!$p&&Q2CQ1n!$pO&O6S7R!y]&S7SQ2a!xb,BQ2S!xb4SO2O2S7TO6O6S7U!u1$dQ2e!wS/1pO2S7V!vJ0u!u;,W!sR'uQ7W!vJ'uO2S7XQ7Vf!t#$YQ2c!vJ,p!vJ+Z!w-,1;Q1ifAQ!$af'AQ2BQ3SO3!#Bt&S7[!#Bw&!$g`%2!vO4!sh56H!sh$f0O3S7\Q2X!sz$!sg'g01]_S7]f@!$c+,!sZ$S7^Q2B!$w^'2XQ7>Q!sO$!s?-!s7$!sZ'g01^oS7_!$dr$1`@S7`Q2Bg01aVS7aQ5kO3S7bO6Q7bO6S7cQ7`!s~$!sA'dO6!~a'!y{'eO4!s$%Q2i!s2$Q1<Q2GQ1!$g4,1!|=&ffAO3S7g!sC2!$h[+7h!s^3B!yW$O3S7i!s\3!$h/'7jQ1ifB!#@2$kO!$h,$7l!$lz=3!$df0!$hK,C!$hK,S7m!$lz$D!#FY$n!wZ&5!$nk$!tY'3!uT&of!tv$p!tv04!uT/q!sA2!uT-r!s\3!uT,sQ1ifEf4O2S7t!uT'u!sV05!t4/v!sA2!t4-w!s\3!t4,xQ1ifFf5O2S7y!t2%z!v`>7!v`<G!v`0{!v`%H!v`%|!v`97!u5/}!tr08!u5/~!sA2!u5,80Q1ifIf8O2S81!u5$82!sT09!so-83!sA2!so-4Q1ifJf9O2S85O2S86!u|>;!u|<K!u|/87!u|%L!u|$88!u|9;!tp/9!tp0<!tp/:Q1ifMf<O2S8;O2S8!$rk0=!sR/=Q1ifNf=O2S8>!u?>?!u?<O!u?0?!u?%!#{a$8@!u?9?!tP/AQ1ifQf@O2S8Bg01bhfAfQQ1PfPf=f9f5f1!#G/~!#G/=NQ65Q4dO2S8Cf\!#G:28Cfa!#G:;8C!#G:Cr!#G:i!#iw864Q5bO7S8D!#GYI!ud%77!#o'0f0p,1nf5!#Gb&!s+$!#G_$I!s+$e!sk$!#G_~!#G_~!#G_6!#GY/!s+$eO9!|$>BQ6vQ1;e!|+9RQ1a!|+,E!|+%B!|+%FO!$~|'!t->C!}0<S!t&0G!t&%C!t&%H!t&'!t$>D!t$<T!~20I!t$%U!t$%J!~21!s~6E!s~<U!u$0K!s~%E!s~%LO2!sq5F!sq:1fV!sq0M!sq%Ff1O2S8N!uk>H!${X18O!tn-X!un0P!s{%Y!tn%Q!un1!s{$!sc-3fX!t`0R!sc%If4O2S8SQ!%#s<K!vM<[!t]0T!sx%\!t]%U!t]'f5Q!$~9'!sa'J!sy:5fZ!sy0V!sy%[f5O2S8Wf1g01dAS8Xf[fJf5f9f0O5S8YO4O4i2h2K!tB%hi2i3RUN!s3$i!}Z'1!}Z%1!~$2:!tu&!sL$i2j1xn201!sQ,12j000i2k1e!||$ki2l2K!$>v$li2m3R1!tD%m!~k2!t74i2n3R1!#IL$n!sS+1!sS;o3R1!t5%o!sSEp2R!sR%p!sRC!s+$6Q!#Fc%!zF<2!xd<B!wi0ZO3Q!~++5!#7D/6eO8i2q3Hd!$H/$qf0O1Q23Q!%3DN!#hm'l!#h_%8[!#hl,8\!#kf$8]!|B0^!t>$!%3,&!%2[$!#{=$!%1]$2EQ!#?X-0!#Tm$8_!$vC%2!}\$`O3Q!%1e+O2S8!$m#$4Q!%1>'!|D62KQ8^O3Q8a!v2&6Q2ZQ!%-{9!u,2bO3!tl$^!s+$`!s+$b!s+$d!t~,7EQ8`O3S8cQ2eO2S8dO2S8!s0$fO2S8gO2S8hQ!%,z'2rQ8bQ2vQ!$~''3;Q3?!s;'!$|k:Q!$|f$3BQ3EQ3>Q3FQ2~Q!${W-!$zO'3O!$ye+!$yq1!#kJ+[Q!$x6-!$we-3d!#k,'!$tv-3mQ3oQ3qQ3u!#B><5Q4;Q4=Q4?Q4AQ4CQ4EQ4FQ4HQ!$mg2!#Bh~!$h^6!$hQ3!#B]-!$gy3!$gf'!$gSC!tq$jQ4k!$e1,!$e\1qQ4}O1S8iO2S8j!$fM+!$eE'xQ!$ev=8iO1S8kO2S8!t/5~O3S8mQ!$eP$Q!$d}$!#DN&O3!#DP+!$dn2!$Ff%6O2S8nf6Q!$dd/>!$d_-=f6Q5;O4O4!#E;C!$`w[V!#EtB!$`;98O6Q!$_XI!$^,[!$\_P!$aP$HO2S8o!$8h&8p!tnF!$]+D!$gg7!tcA8o!$[l/O6!t3,!$[o'!#qmD!s+$A!s+$B!s+$C!s+$Di2r4__x6!s4$!%D7$E!|-9!$Z#,!$Xw+!$Yq%8Q!$Yg6!$Y]-7!$ZQ1!#sI'7O2S8q!s<&!$M&'!%3P$S8r!$Yt$5!%$x%S8s!sP&72Q!$[i&Q7!%$;%f8O2Q72!#sl1!s+G!$YuBr!$Y{'!$Yq%A!$Ys03fZf\f_f:O?!w;$!#ts:J!s+$K!#MIGM!s+$!#MIBO!s+$!$X{C!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#nT~!#nT,!s+$eQ3bQ!$O?1Q!$K]'?O6Q6AQ6EO6Q6GeQ!$:C/!#n#+6LQ6SO6Q6TQ6WO6Q!$74,6]Q6a!#=%%!$1m'6kQ6o!s;'!$+x&!$+_68\!$+_+8\!$'&$8t!#CD-!sk$g01eS!#>,+!$+_/Q!$+Z'6yQ8tQ6zQ2~Q!$'Y76|Q2}!$'1=6}!sF-S8u!#>X+!s2'!#kE/2|Q3T!sX0v!#>@%7!~:%!sI%^!sI,3S8w!#>}+!sI+71!sI-!~k'N!sf'e!sC$Q1|Q3fO1S8x!}~'|Q3gO1!sM'h!sj&1!}y$yQ8x!s@'j!s@-g01fc!{/%!%6~:s1y!tX$s!s+$jS8z!ta&8y!}X$s!s+$jS8{!$,541o!te$nO1!uf'|!$,F~!$,F=|Q72O1S8}!#|b5|Q73O1S8~!#|j>|Q74O1S90!#\^1!$+|'!$+i~!$+i-!#:m9gO6S91!sd+91!$,,H78Q79!#7},:!s2+S92!#7X4Q!$+`~!$+`~!$+`l!#}p77?Q!#}F,7A!|q$!#};77BQ7DO6Q7EQ!#|'26XQ6sQ!$G_-6x!$Ce+93Q8]!#|>%8\!#|>193!#|>'8]!#|>1Q!#|9$8b!#|958gQ!#{2'8fQ!#z/'8eQ!#x0'8dQ7ZQ2[Q8c!#x<+!#6F'1;f0Q8`!#6E0!#z51Q3S!sI0\Q!#5k-1!%I%&3VQ1Yg01gDQ1:Q2O!#Qd$Q1q!#5b'!#y$%!sT$70!sD$21!$1:~!$1:EJ!$1:5O!$1:^!$Yp%!$/c~!$/c~!$/cd!%jc'7>!yM$!|V+!|B'!#{1+O4Q8h!#{3'8aQ1NQ!#zt$!#z_$!#zJ$7jQ!#Xt-1!#Xt$94!t+$Q!#zG&!#gC?3!#X10Q7mO3Q!#y~1!#yg$!#yR$!#y=$7s!tG04!tG&5!tG&t!tG,NQ!#x|$!#xg$7x!s^05!s^&6!s^&y!t}D7!t}3{O3Q!#xC1!#x-$!#wq$80!t?08!t?&7!t?%!#wn$!tu%!#wX$84!sV09!sV&8!sV&5!tmB;!tm287O3Q!#w41!#vw$8:!t70<!t7&9!t7&;!te+=!sN0=!sN&:!sN&>!t]@?!t]3?O3Q!#vR18A!t/0@!t/&;!t/&BO!#{'0A!sF&<!sF%1ifRfA!#n=A!tS1!#c-+S!%o93Tf!%o9+!#xA1C!tG$!tD+UfDO2!%F}'!$`4DV!$^i;4>!$^Q&S9=O3Q4Zg01gjfFfVQ1PQ21fUfBf>f:f6f2!#Cl~!#Cl68qQ1Tf7Q1xO2g01iAS9>!#;g$f8!%p[&O3Q!s;/UO!%X0&8Q2O!#<S$fB!#R4%9O2Q1Tf:!sw$Q!#8='!sf+<!s{7<!s{/<!s{,e!#8p2!sX+@!sm7@!sm/@!sm,j!#9K;!sa+E!sv7E!sv/E!sv,!#9~&R!$LW0I!#VS&fR!$LT0C!#j2'!#:F${!#Ff^[!#FfCb!sHC!#Fl+g01i[S9?!#[/T!%7u%!$xG$!&0R&S9@!$h5&!sz]66!$hyG!sS&!$iN&!s$$8!#I1H!$oA$xO2S9AQ77Q92!xb,3!xw73!xw/3!xw+!#Z<:f0fLfAfBfn!#Dz%!#Ik%i2t!%-k%!%0M$ti2u!s7&!%0j$u!tr$!#Xt$R!#@5GS!#@5GT!#@5D!#A%':!#@[M!#Y|$!#@a:!#@[-!#@m$!#@a:!$'/'212!%<p$u!#El~!#El65}Q9AQ8C!#4w'2O2S9BQ1Tf3!yB&C!#4}+8C!#4J48C!#3o=!$0<,!#3<1B!y^'S9D!#3?2J!#3?;!#3B6!#j\$!#:6$!%PM12O2!%Pk-S9E!#j{E!#3NC!#hmFS!#hb&9F!#TOZeO6S9G!sd+8D!#giL!vI'}Q9B!~&,PO3!#T[,HQ!$2w$!w9%3O2S9!#7p'S9J!~=5!#eS$f0fE!$3@$!~G$!%:z$!#U4-!{/&!~1~!~1~!~1wO<!#CK=GQ8t!$3j<W!$-7,!#B}$Gf!&3b/!$/u?!#DM:X!s|1!#I\'!$3X>I!st<Y!$%K-9!$2X%Zf0O2S9LO!$3XBJ!s~<Z!ur4J!s{%M!$3U6K!sn:1f[!sn4K!&$e$!ub<M!$$+19N!te-]!#H&3^!#H&4!su$!s]-3f]!tT4Nf4O2!$3C=P!v8<`!tQ4a!tQ/!$3=6O!ss:5f_!ss4`f5O2f1Q8Xf`fOf5f:f0O5O4O!$-J$h!s+$!$2zB!&B&$5!}8+!$2u3!|&$k!s+$!$0g$li2v3R1!%PR$v!t,B!sY%m!t,7!sL4n!sLHo!sLH!$3&M8a!$3&?!#PO1!$2kA!s=$qf0O1i2w1sn200112w01021112k1112!#B&$wi2x3Hs!wr%x!&/W$}Q1v!&Dq'!&AH'!s8'3S9OQ1|Q9OO1S9!sH&9OQ9PQ25f0Q9O!$3}L2Q8[O1S9Q!$3n'9R!$3n$9S!|a0!#7n$4Q2H!$2rB9T!&<m%!vy&6^!$2r76^Q!t12UO!&:o06^Q2<O2f?!s>5!$Q:'!sW4!$NU&!sX4!$LU&!u2$Q6^O!$5D+9V!$3J/9U!$3J2!u&'!&2651Q!&9e,9!%#t':Q9!%#t%9X!yN/!t&$g01j?S9Y!s{%!$4>@9X!$4>51!#t='L!#u7@3P!#t]-9Z!#u7+9!$^l,!#tu'3[Q!#t^'!&,y/`!#u%-9[!#u%53c!sI0\Q8zQ8{!$5?48|!$5?&!$59~!$59'!#G0+!#rv5!#rn?!#rf,Mf6O1Q4h!we%!#f=%!%^e6!$4[0!%r<+z!s/'{Q54O3S9]!$4@1!$4^-!sb+!$49&51O3S9^!$4u%!$48H!#H+%!$3y45!$3yJ!$3W[Y!%feD!%lF-9_!%lF~!%lF&O!%l8,^Q!%pU/!tI~!tI$!%m[68oO3!%mM0!tT[!$6C+9F!slE!#Ke,!sw;f!#yX1S9`!$4{`!s+$!%g|7>Q1Nf6Q9!#\f'!$4}+3Q3WQ5rf4!$4L,5tQ8sQ5v!#M&,aQ5wQ9a!#X/7!s+5!%fNL@O2fAfHf@Q1RfGfEfFfMf2fVf9O!#qk$!#{e1!%Qy~!%Qy~!%QyNbQ!%c1%!#X9]1!%Vc,C!#7523rfH!#75;!%Vc,F!#750X!#Vk$5|Q60Q!%N\&S9!uF%!wh/Z!s+$[!whH\!whH]!whH!w>ZO!$7&:3!wLoB!wL6G!wLVW!wL%!w=~!w=~!w=/!vxi69!vx569!vx>!%Yg,!vx96;Q!%W,&8O!%/f&9c!w5~!w5~!w5,O3!$?8,!$<D%FQ2}O3S9d!%S/&6I!s8&e!$?TG!%,E038!#dF%f!#I3%9!&_h%9g!$0;%9WO!$0;1fO!$0;&9g!&Ui&9!%wb$:!%Pf69g!#T[5!&U]8!#N%-i!#JM,i!#JM%j!#JM3!$W`1!t:-g01kOS9kQ1K!%F:5!%E}&S9l!%Eo+9l!t6&mQ9jg01lmS9n!%Eo$nKS9o!#J4%7V!$XC/!#Jo+H!#{B$1pO2f0!&$[%!y6$2S9p!#J},!s2'1u!sc/f0!%3k$9q!%FB2oQ1s!%EG;1sf0O2S9r!%EG61sQ1P!}li!xr&s!#Sl%s!#:B49s!#:B=9s!#:BA1!#j/=9Ef1!#ip-t!#ine!#DbC!$T#L7O2S9u!#I''vO8S9w!tODg!#jjZ!tf?9u!$T&1S9x!uHHg01oiS9!xb$!%x|&9z!&1e09{!#FlN!x@'}Q3sQ9I!#Em&|Q7:!#FG%4!#l52}!y|'r!&-w&9~!z-%:!#F:Gf0f@p,1nf4f2fKfNO!$PU$!#Eg4!#8W~!#8Ww!s@%!%@Z11uO2S:1Q63Q1s!~Dj!%y%$sO2S:2!#==4:2!#===:2!#==A!~A9!~+g!|}E!{mJ!~7&9z!#Q3'S:3!#tXU|Q9H!vk'r!#t^$!$#S=!z|6M!#t<5!#Db~!#Db~!#Dbe1TQ1s!%t9$:4!zV64!zV?4!zVE!$1;Ug!ygI9z!%wX0:5!%VoGn!ui$r!&0:%!%vu3!%-p%JO!%-p4!#Fi~!#Fi~!%N-,1u!#AA$:6!%N-%!%Eu$!#FW7!%j{$1p!%j{,!%F6'!$P-19g!$P-/9l!$P-+:!&uj&9i!#G#$:!&uj&9i!#G#1:!&uj+:8!$P<2!#F|3:8!#F|6!%pS'9R!#Fe,R!#EU$:9!#Fe4!%p40!s{-g020L!%p4%!%or$:9g021kQ2~g023JQ2~Q!%mz3:!#In%::Q9S!u_'R!u_3:!#I`+S!%hb1!$Ru%!u_+T!#no0!$S3+Q2!#Di$;!%j{&<O2S:;!#nw32T!'&b$:<!%A6$:=!sE32BO2S:>!%>W$:?!sd4pO2S:@!%<]$:A!#o1$2TO2S:!s_$CO2S:DO!#lx&7IQ7JQ7KQ:;!yN&q!%Q9+Q2[Q:=Q:D!#mm&NQ7MQ7OQ:<!sS+!%PW'!sS$?Q:C!sS'SQ7QQ7SQ:>!%O:$6q!%O:+!%O#$!sY$AQ:B!#Jp+7WQ7YQ:@!t-,!{'+!#nJ'1!%MN%7[!#sG%!%Mm87\!sE+7c!%Kn0!$O^'9V!%Kk17gQ!%JIA!xO0!$O%:!%H_$7vQ!%G\A!ss2!$Mw88!$MJ&!%ESA!ss1!$L}9!%DM$8=Q!%D/A!ss2!$L;88Bg024i!%CI5!#;3f8CfT!$9P5Y!$9PF!#;$1i!#BX~!#BXS!$7]Y|Q!$7%?!#Ak+_!#Ak5I!#;U~!#;Um!$Ze0!%Bi@:9!$5}28EO3Q!%BIK!{J2G!$'6-!%B%@!s`2IO3Q!%AaG!s^2KO3Q!%AA:!sQ2MO3Q!%@yA!$%b0:EQ8PO3Q!%@Y7:EQ8RO3Q!%@9A!tR2TO3Q!%?qB!sY2VO3Q8Wf1Q!%?=$!s`$!$34H!%?0/!$34>012l!s+$!%>qC!s+$!$2Y~!$2Y=!%>]A!vU2!%>FCy4Hn0!'Oz$yf0O1Q9Pg026>S:FQ1rg026^S:G!$2,$r!&|e&S:HO2S:I!$Q\,:JO1S:Kg027;S:!&}~+Q!$Z=$N!$2E%!}&,!'G10:M!uF$!sD&!$2]911Q2mO1O1S:N!#c_':!&,g$S:P!sv0Q!uI$!'KY02=fB!#A]$!%?\?1!'[f,2U!t3%!$3o%:SO!'K,%srcQ3WQ1P!uz,O2S:T!#Be-!%@H'!vE-U!wW&!$21,:V!tz,8!#6W$5Q1ifB!$4d7!#3|+!v`0Q:QO3Q:V!xY&6!%g3'Q2LfB!':j+B!#DE%W!%qg$:XO3S:YQ:SQ36Q:W!ty/ZO3S:[Q2XQ:UO3S:\Q2k!si%2RO2S:]O3S:!$6/,:M!tk'Q:^Q!wV2_!#Ev1:!$6/%A!s>5!$6/8:!$6/::!$6//!s?1!wv$!w[1!sq&XO2!uM$!w/$Q:!$6a,!wZ%`!#KA%!uK-!vg%kQ:XO3Q!'Hh/Q:_!&6;0!{F1Q!'H9'2zQ:XQ2qQ2{Q2~Q!'GP-:XO2!#Jt$Q3!$<\$bOB!#Ln1:Y!'CN0!s?/!$7b0!t_%!$7],!sa1!$7]A:XQ1!&2I4fC!y],C!y]&a!y]&b!&2R'!$7k-:c!#H;&>fB!%wr$:d!t%/Q:bf0!sZ2e!#lH+!s2+!$8G=!$80-!$7q?2sQ:LQ:!tS$fQ1=Q:Lf2Q:KO3S:geS:hQ:gg027ZS:i!sE&3!sE$!yO$og028AS:jf3O1g028aS:kQ1PQ:JO2S:lO3S:mg029>S:nQ:L!t`$=Q:LO1Q:j!si%O1!tP$Lg029c!s9%Q:jf1!sI$f0O!'jG%:Lf1f0O3g02:@!#8g$!v<&!%-t&:of3Q!tY%!#P{%!s3%O2Q:K!s5$k!&a^%!sW'pQ!#7G$qg02:c!sI$!tq%oQ:FQ1of!#9^$jQ:jQ:pg02;HQ:JQ:J!t-'JO2O<S:rO<f0O4S:sQ!ue$<5S:tf4O!'<4&:jf4!#3D$ug02<Zp,1nQ!#8|$vQ9!'[5$T!s;+!uz'Ip,1nO3!#@N%OQ:H!'20$!sF+Q:H!#VW&wQ:I!wU%=<!#aE%0!#4d-xO2S:y!t:+!tc$x!sq,k!s7'S:zQ:x!tC/!';x$!sO'zQ1P!tB'{!s^&!#\-$!#8>-|!yv$!$>c~!$>c4!$_=%}fJQ9BQ!$_%/~fX!#LW2!'@?&f@!uG%1f]!#Lf;!sR+E!sR'!#Lu&Qf6O1Q9D!#3E$fm!$?=&!s%%!y`&!s%8!%M+C8kO1S:}O2S:~O3S;!$?p&!%LV'8j!s/'mQ54!$?A$!'428qQ:}O1S;1O1S;2O2S;!'5K0;1O2S;4!s:&;0Q!$@82!t{;;4O3S;5!s=&:~Q!$AL$S;6Q!'4Q&g02=^!s-%>G!ur$xO2!$Ay$;7!t@'!t]'!sq+!%O3+z!t[+!t_%5!t_A!tL$8!su'4!t_&!t\+Q!tB+!v<+;2O1O2!sE'!sa-!tX28j!tX0!tZ6;6!t`,!uI>!w~+!$Da-!t%3!$DP1!s='!%QhA7O2f9!%Qe0!sD-9O2f5!sD,!$E'-!sL-8O2f4!sj-3Q8n!$EDG!#zfK!'e$%2S;9!#h|&;:!#|7Z!%R|Z;O6Q!$F6~!$F68!'8-1CO2O3!$FI~!$FIH!w^,7O1!ta%!$FVN!$v~:!&aCYUQ!#~]%RQ9@O3S;;O!$wKG]Q5JQ!sS+O7!tOX;;!&te/!yT;<O6!#hD$!v8~!v81;9!v8-I!yJ$S;<!v8IR!v8$9!v8E!uc9=O6!t/H!t\'!v8G8p!{OD!t@?!%ZZ%]!uv'!wNC!$ro[!wYC!$/'0;=!t6+!$N1+O!%\:c!s+$ri2z4__x7!s4$zi2{4__x!$c+${i2|4__x9!s4$|!s+$Ei2}4__p!#Fj$}i2~4__p!#GW$~!#@1G9B!$OF%;Q1Tf5!'SI%!#Xy$!$OM+4!%\z+;O2S;>f6!$OW-!%]J&8rQ3WQ;>!$Ou/!#Ed-1rf!#Uh-;?!#EJ&f9Q;?!#Eg,;?Q1PO2f>O2O2!si+f7!#Z#$f8O2S;@!sc+;f7!sb&f@!s9'Q;@!&_Q%!$P9$:O2S;A!sW+<O3!s?&;!sm,!$2b0!s<&=!s<3!s\$<O2Q7!s<,!s+n!%_5Hz!s+${!s+$|!s+$E!s+$}!s+$~!$S$%!vK$DO2S;B!'U~%;C!uM&V!uM%!uD%!sI$DfEfLfXfVQ:jf_O1fD!#^9$RfKf4fIfJfQfWfYfZf[fAf`fcf9O!#h2$!#jB-!&-]$K!s+$M!#jBG!$zk$!#jBBR!s+$!$z?B!$U4$!$z?N!%`T4!$z?X!%`&/!s+$ti303z!'8t$3!tG%Yi313z!'9@$3!'&C$Zi324cstr!s:$2i336heq_i!sW$33i345!s6$!s5$4!$U5+:hQ:gQ:sQ:mQ!#Q=%:uQ:vQ!#P4&Q:yQ:{Q!#Ne%!#sR`!#N5$3rfB!#N52!'9>$!$QQ3U!$QQFJ!#Mo0e!$QQ5!yd%!$o;$U!ydHV!ydH[!ydH\!ydH!y:^!y,'p!x~-!s2$2!s+$!y>%4!$V`,b!$V`4!#Zo'1!#Zo$;EeS;FQ;EQ:iQ:g!#U&&jf2O1Q:lO3S;GQ!#ZF?of2!sV'!#YX'2!#YX&:qQ!#XX';HQ;GQ:tf3!#XS-!#8&%I!zK~!zK%A!zK6O!zK6T!zKVd!zK~!zK~!zK~!zK&Q!yr%!xi0!xZ~!xZ$69!xZ5!'5,$!$ZX3T!$ZXF!xZ:!$ZC-!#4#~!#4#~!#4#p!$[;-9deQ9eeQ:Wf9O6Q:dQ6KfB!&bN&:Y!#iZ$;JQ6MfB!&zM5:XO4Q6QO3S;K!&bN';L!se+2BO2Q6UfBQ;K!sV%!&\g2:XO2O2O6!$<;&Q!$[1%b!$;33:Y!$[19:Y!$[1511Q2nO1S;M!#vX';N!$;R+;N!$;R$;O!#m|B!tB-Q!$[4'9mQ;OQ9nQ2~Q!$ZV'!#t<$pO2S;PQ!#mA'!#m71!#n&$!$Z`&!#m>,;!&4J,!s2+!$Z`-9q!%#V2oQ1sQ!%tS79r!%tS-!#mZ&!$ZL$!#?K~!#?K91|Q9sO1S;R!#?S4;R!#?S4;R!#?S=;R!#?SA!#Ls$!$4;wv!sHD1!sHD!$P7,!#Qr89{O6!$XWX9BQ92Q9}Q:0!#L4F!$5;-D!$5;%AfXf[!$W~5!#6:~!#6:~!#6:q!sj%!#C7'!$Xk'!#</~!#</9:2!#</4:2!#</4:2!#</=!$YJ,!#</8!|[~!|[O!$Xs$!{v\!#FF$9!'[W-!{uKWfZ!{u~!{u~!{u~!{u&!{\~!{\=4!{\64!{\64!{\?4!{\z6:!#99~!#995:5!#8xU6<!|$-TQ9!'S<1!|$G3!|$~!|$~!|$~!|$0!$\],:6!&,E%;Pf8!#H21;JQ!#GS,!$\R&BQ;K!$\R836Q9g!$YP$;S!#Fs%;N!$<y$;T!#U/%;NO!$Y^0;SO!$Y^&;T!$Y^-!#H27;T!#H262L!#H5&5Q:!$\B'5Q:!$\B%;UQ:ZO!'HF41Q!#HO-V!#HO,V!s_&W!#HO4!$\{,!t_1g02?0Q;U!+ZD%2y!#hF&!'N6,!+vj,S;XQ:ZQ;Wg02@N!$]G$Al!'Hg+:W!#H+%!'N;7!+e{,O2O2S;YQ36Q:a!$/W,!#H[&!$:P%ZO2!x9'k!x9/k!x99;T!x9&!&AW&!v>$O3S;!'S;&;V!x93!'S;+;!'S;/!$;b5[Q;[!x9;[Q6l!$>,%!#MP3!$Dz,;!&C8,;!&C8%;]!wwA!tE0g02CJ!&C8%;XQ:UQ;]g02Di!wS%FH!wS-d!wS,;Y!tk$!v|%S;^!#M0,^!vc/:UQ36Q3R!#n=-_!vZ&!s9+!v_0:U!v_,_!v_0!tI&:UQ;_O3Q1\!s4&1!&5_+!tb/`!xc'UO2S;aQ;_f0!#5d%b!#SN3[Q3K!y#'!#SK1:SQ:ZO4Q;KO3S;b!#SK&!yC5!'S|%;c!yC'!&b2%;d!yC'!&9,2;c!ub,d!yCB\Q;d!#Sb7!$go&:O!xy,:!+d5%!$Uy0!xy5!s{0g02Gg!$go+:]Q;eg02I!+\u$2Je!xy-]!xy,!'XF$C!$H1$;f!#R^/!sP0f0Q!sE-!wc&]!'XF$:]!$:i$6fQ:]!w\+\!'SP'!#X%4XQ:UO4Q;bO3S;g!'SP;;d!w\&hQ:P!#e/&O!wN3!'XL+:P!wN3!$i^1L!te$BQ:]O3S;i!$JT0!&=y-!$ip1;i!$ip$;j!$J`3;i!$Er$;k!$ip$;l!sE32BO2S;m!$ip$;n!sd4pO2S;o!$ip$;p!sE3:SO2S;qQ:TO3S;r!t'4XO2S;s!$MJ$;t!$J~$;iO2S;uO2S;vO2S;wO2S;!vg$yO2!#YE-!uK%z!xT-fB!};,!&O^%fAQ;{!xa%fAO2Q;zf?O6Q;j!#]M;]O4Q;gO3S;|!$k\0;lQ;y!#8m+!'=V17N!#^h&;k!#8,%|!$ko0;nQ;x!z[,!'=/47RQ:]f>O6Q;m!#^X%|!ta%!#^X3]!#^X'2[Q;pQ;!#[0$;Q;PQ!';s17X!#?E&;o!tg,p!tg/rQ;v!tg'Z!vn-!w~$!vo'}!ue,1!#;`/!#6_,~!sX-!sw'TQ;}!}&'T!}&%1m!s[-<0g02LD!,'j'!sA+3S<1O6!vt+q!v1+:SQ:Z!v14Z!v10tQ;!&Te&:UQ;`Q;aQ;s!vt,XQ:U!si4U!si+!ua0ifC!$Uy/C!'>s':SQ;~!'=O$:U!'?'$;fO!'>x>!sp66HO3S<2Q:SQ<0!ss0f0!sr3Q:T!so5!sb$f!sa1!'?:&!se+7]fB!$X41!tG%!u<$!}W$<4!sg4!s]%!s?'!s4&!sX&!s4$!sp'Q7_fBO1Q!'?a$`Q:S!'?Y&O6Q7d!'?v%Q<0Q!xC%!{N%!xJ%!&CZ+O4Q:`!$r|':V!#37+7ff!$Ws%!&Cf?!$Wk594!$Wc'Df!&@^%!s$%!$sy?!#6\/!$_T+fE!%q^3Ff!&=&87ofE!u%&!&DH>!u%75!u%+Gf4!u%1!&D^A!st76!st+Hf5!uuH7!uu<I!uu19MO!$v71!&E0<!ti77!ti+Kf8!u]1!&EF9!sl78!sl+Lf9!uUF;!uU<M!xL4N!xL4!&Ev9!tg79!tg+Of<!uS0!&F42!sd7:!sd+Pf=!uKD?!uK<Q!uK4R!uK5!&Fd2!t_7;!t_+Sf@!uC,!s\+A!s\8<!s\+TfA!u;BC!u;<U!u;4Vf!&G2=!$cT7fD!$cS0WfD!u:4E!sI1XfE!u#@G!u#29KO3Q!&&N2!t&'G!t&1[fHO2g02MKfKfIf[Q1PfZfEfA!$}i'!&I+B!+;G%!+Pm$5kQ5lO4S<!$z#$!&I;0!+;K,!$+o'K!$`A$!$`Q'L!$`Q,Q:jfL!$+o&<6!$+oBL!sV'!$+o'L!$+o'l!$+o'Q<6Q:tfM!$+l-M!sN%!#si~1T!+in+<7f!#a@$ZQ1[Q<7f!'R$$SQ1XQ<7fj!#aH5<7f0fBf4!&:x$;A!#^9%!x`$fv!#s^~!#s^v!$N$D!+Zb'!#au-!yk7!{I$!#jw=TQ1Pf4!#atK<!#jv%;fifl!#at0i35!&E?$2!{'$35!#am<!s@7!s:K!sh$!#a7L!&;h'2135i363z!+O+$3!u2%Ti373z!+Qx$3!+OE$Up!#jG41!#}8$R!s+$!+{x'wf!&IY%<!'uB$!&pW&fOQ3Xg02NbQ1RO1S<9!#F+%!si+!sf$3WQ:jQ:KO1S<!$Gh-<;Q:GQ1s!$z?%<!#<b$!#~K&!sn$p!,L[,oQ!sW$f0Q:H!sN3Q:J!t>/!#J#-Q:I!sR+!~8/!~+i!uW'1rf;!uQ/!&TI+2f;O3fV!#lz2!s`/?!s`/=!s`-?O3fd!$g?3!s`-C!s`/>!s`-CO3fi!$gV<!si-H!si/!tX-fHO3!#n<:y!%IfG!~<@PQ1o!$V+&Z!$Y>$<@!s-$Q5J!~U,!&Q7E!yz+x!u3-0O3!~0%f0fNO!#iv$!#ll-!&Dy$!#l@$Y!#llG!$}w$!#ll~!#ll\!&DI/p!~A-Q<:g02OCQ:J!{cvOQ1PQ<<O2!{E6!sB%=O2!{#6!sB%>O2!za?!sK%?O2!zCA!$V#5!$if$!$jp'!+{s+!$o%'zO3S<A!$nS%Q55!$jC'!s[+<AQ9]!sB'!$i\,!&P0B=!&P%-!$hbD!$g}~!$g}85!$g}K!$aRQ!t=96!$`%CZ!$a2JY!soH!$`rN!$_\D!$^n,!sj;G!#@]L`Q<@!#@]1!$_ZUE!s+$}!s+$!$^f677!$^T%5Q1Tf4!$^T09!&/6%1=Q1of2f3!$\j&!,4>%f2!$Yo%4O2!$\q%5u!sA&5!$\Q77!$\Q6Q1rf6!#75+!#BU?!#Ba7!s+$B!$[b7;C!%#q&;BO2Q;D!#~%%Nf4fIfOfAflfo!&/i5!#8A~!#8A~!#8AQ!&zX$sQ!,fK,3XQ<9O6O?!#PJ=JQ;e!&V2<\!&Px0!#Y`'!%GG@K!#SG;!&Qp4K!#SG,!%Ga>L!sz<^!#TC3_!#TC4!sx6M!sx<_!tt4M!sx%!sk5N!sk:1f`!&TS5!&V%@P!%<21<B!tb-b!u\4cf!&V%8!s]-3fb!tT4Q!&V%AS!v5<e!tQ4ff!&V%AR!ss:5fd!ss4e!&V%+efR!'b5&!&V%z!%Is'v!}Q2!sx4i383R1!tS$38!t#7!tM4m!sLHn!sLHo!sLHp!sLH6Q!#iG%!%Jn=!xk;D!wv18!#\L,!#7l,!&V]$212:i391!$f~$!$rZ$yf0O1!w'$!&Vi9!sL$x!sLCi3:4H12'!t$$:i3;4H11!s4%;g02Oa!,s&4O3g02Pi!s?23srcp,1n!,rx%3HOKO6!#UG%P!s+$Ni3<3H!'g|$3<i3=3H!'g/$3=i3>3H1!vy$3>i3?2H!s?%?i3@4Hret!s4$@i3A3!s3'Ai3B4regs!s4$Bo").
Qed.

End ALL.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
