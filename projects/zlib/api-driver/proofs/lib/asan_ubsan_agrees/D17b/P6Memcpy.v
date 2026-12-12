(*                    (P callee kits,          ): U6Memcpy carried to the dsl plain image (Src_zlib_checksum_fuzzer_dsl, AddrP)
   by                    memcpy's code is fact-for-fact U6's (            ), so only the image is renamed. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: the UBSan twin's names, re-pointed to the P table by                           *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Src_zlib_checksum_fuzzer_dsl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyMIS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyC1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyC2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require D17b.P6MemcpyC3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_P6Memcpy () := KReplay.lz_vm "#$DyC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees5Hoare6ret_okI!t\+4Init5Logic2eq!t-^8PropExec4getrK!u@D!vU>1Z!vN/!tp-4True01C!t'@4BvWf!sIA7Z_to_bv!uce9u64_range!vq83and00C56Stdlib6ZArith6BinInt1Z2le!u|@!u`B;bv_unsigned!t2>t!sB<3powC!u-76eq_ind!uJ29Datatypes6option00C9!v`Z4D17b<P6MemcpyBase4mem!zW;x00I!wr[6CatSim6msteps00C:!|P[WorldLSrc_zlib_checksum_fuzzer_dsl1M?loaded_segments!|^fmkst!sm\<Ref!w&%Lib5keeps!x`88!x`%_r!#3ga3at_!sib4at_0I!{~?!|`=3sub!sC<7sub_0_r!sG<6eq_dec!sF=modulo!zc26Specif7sumbool00!w#83no!x4j:runs_transK!|=;1!z6e6regupd!sofv_andiK!#5w;1K!~:j!#9+82eq!#9d-!#4y92!u_\7WalkTac?step!ua$_at_pc!#5r`CP6_code_31000_32000;W_m!xt$_x0!t+vF!t+,!#8H;4!{I%K!sFA2!tlvD!tl7!#C;50!#;{@5bv_eq!{<iddi!yLd>!yL$beq_tk!yK~!yK$4!yK~!t+y!xc,4!#<8ec_eq!zxB1!#8K;4lan!#BE<3ad!sC>eqb!#9k>b_eqC4!sF&9micromega9SatDivModCZ_mod_nonneg!s,&!sw<>pow_pos!sN&!#B17!#Gp$!#<6<:pow!t6C7div_mo!um>mul!sC=div!sC<=mod!u9$bou!w;>!sM$neg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!y<=list02I!wt5:ZM!s1';!tv%!zc$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol!#NFA!t_L2!vP<3nat!sEC1!vBN2!sRN1!x6B1I!sFA!x&76VarMap1t!v;8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!waC7!sQ'0C!su;5eK!#ON>4uni!t\?4kind!x+8!t|37!sJF4K!uHL1!{=>5PExpr!sI8!st13Op2!y9?!us$!t8F2!sIE3!sIE5!t~I5!vgF!sJG3!t=I3!yQ<8B!sq&!sH6!}F-CZ!sT$Checker_sound!sXA=!sX0!sR6!|6&4f!zy5!#:|$5False!#WDo6land_3!#Cu\StepTac6u_Z2bv!x}E7!u3ou_an!#F&^SeqExec9getr_zero!#FucA!sq$!#Pq$s_miss!#43<prod!#K9>!sF$1!tad@!ta0hit!#PBC!#Sle4btgt!#Kx@9bv_!#`s%!#QYid!#QY|=!#K4+11!#J0u=F!t-~000=D!t-0!xNd8!#P5$_0!w1~_x118!w1~!t-{!w1/8!#SOjne_f!{A~!{A'c!w6~!t-{!w6/c!#_Zj1!#c[h9keeps_!#bO^!#dS0!sv%refl!swi?not_in_regs_dec!s|i;callee_keptC;!x`_8!#>/&3FXG3ALL9al_finish!tyj!vp%trans!}cn!#^4$!#Vb;eqb_neq!#wvAbv_wrap!v`r7mis_run!#tC8or!#NeG6!#aXmf!#g}~!~w$8!#aX~!t+x!#5'+8!#G{D!#>ou<!#e5,!t,wF!t,~00<!#e7,4!|Mr5j_run!#c~<to_na!$$'=minI!#[|?!#W}6;ZifyClasses7rew_iff!tQ=of!tQBax!t2B5mkrel!#x@77iff_sym!t,34Znat5Nat2Z7inj!tp$!t3Dapp!sK68ZifyInst@!u@%_!vr%_eq!tC>9is!#fYB8min_sp!#{Q=8max!sH$!#VEC!#aW%5!sOK7!#57~xc!#57~!t+xD!t+~!#4l-10!#4l~!t,yD!t,~!v;1!#8%~!t,z!v;-!#R#\!$0a$7at!#{4$!#B?qhl_loop!#D,<add!$1$6!#4|$Z2Nat2i!#Xe]CatExec6wbytes!wJa!#_X0memk_n".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Existing Instance PropExec.fx0.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.SeqExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StoreOk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.WalkTac OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.MmapSim OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.RefMemcpyLib OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyBase OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyMIS.P6MemcpyAL OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyMIS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyC1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyC2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.P6MemcpyC3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import D17b.P6_code_31000_32000   .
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
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x120)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k Hret H1 H11 H13 H12 Hk.
    set (m := ((n - k) mod 16)%Z).
    pose proof (Z.mod_pos_bound (n - k) 16 ltac:(lia)) as Hm16.
    destruct (bits_lt32 m ltac:(lia)) as (B16 & B8 & B4 & B2 & B1 & Bsum).
    assert (0 <= Z.land m 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    assert (0 <= Z.land m 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 1)%Z by (apply Z.land_nonneg; lia).
    assert (Hl16 : Z.land m 16 = 0%Z) by (destruct B16 as [E|E]; [exact E|exfalso; lia]).
    eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x15c)) : word) (MK (n - m)) rom)
             (fun r => getr r 1 = ret /\ getr r 11 = at_ src (n - m) /\ getr r 13 = at_ dst (n - m) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
    { destruct (al16_run _ _ _ _ _ rom HOK regs ret k H1 H11 H13 H12 Hk) as (r & R & P). exists r.
      subst m. split; [exact R|]. decompose [and] P. repeat split; try assumption. }
    cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
    eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x17c)) : word) (MK (n - m + Z.land m 8)) rom)
             (fun r => getr r 1 = ret /\ getr r 11 = at_ src (n - m + Z.land m 8) /\ getr r 13 = at_ dst (n - m + Z.land m 8) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
    { destruct (al8_run _ _ _ _ _ rom HOK r2 ret (n - m) m (Z.land m 8) S1 S11 S13 S12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r & R & P).
      exists r. split; [exact R|]. decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption. }
    cbv beta. intros r3 (T1 & T11 & T13 & T12 & K3).
    eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (n - m + Z.land m 8 + Z.land m 4)) rom)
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
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x50)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k q Hret H1 H11 H13 H12 H15 Hq Hk.
    destruct (Z.lt_ge_cases (n - k) 32) as [Hsmall|Hbig].
    - (* [comment removed for export] *)
      destruct (bits_lt32 (n - k) ltac:(lia)) as (B16 & B8 & B4 & B2 & B1 & Bsum).
      assert (0 <= Z.land (n - k) 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land (n - k) 4)%Z by (apply Z.land_nonneg; lia).
      assert (0 <= Z.land (n - k) 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land (n - k) 1)%Z by (apply Z.land_nonneg; lia).
      assert (0 <= Z.land (n - k) 16)%Z by (apply Z.land_nonneg; lia).
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x58)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x50 D_memcpy_x50.                        (* [comment removed for export] *)
          stepb_ft F_memcpy_x54 D_memcpy_x54 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        set (m := (n - k)%Z) in *.
        eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 16 + Z.land m 8 + Z.land m 4)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + Z.land m 16 + Z.land m 8 + Z.land m 4)
                           /\ getr r 13 = at_ dst (k + Z.land m 16 + Z.land m 8 + Z.land m 4) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (t16_run _ _ _ _ _ rom HOK r1 ret k m R1 R11 R13 R12 ltac:(lia) ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (t2_run _ _ _ _ _ rom HOK r2 ret (k + Z.land m 16 + Z.land m 8 + Z.land m 4)%Z m Hret S1 S11 S13 S12
                      ltac:(lia) B2 B1 ltac:(lia) ltac:(lia)) as (r3 & RUN & K3).
          exists r3. split; [exact RUN | eapply keeps_trans; eassumption].
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x74)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k)
                         /\ getr r 15 = Z_to_bv 64 q /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x50 D_memcpy_x50.                        (* [comment removed for export] *)
          stepb_tk F_memcpy_x54 D_memcpy_x54 ltac:(cond).         (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R15 & K1).
        assert (CASE : exists regs' m,
          msteps RSEGS (mkst r1 ((waddr! (AddrP.f_memcpy + 0x74)) : word) (MK k) rom)
                       (mkst regs' ((waddr! (AddrP.f_memcpy + 0x3c0)) : word) (MK (n - (Z.land m 2 + Z.land m 1))) rom)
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
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x48)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k Hret H1 H11 H13 H12 Hk.
    pose proof (u64_range dst).
    set (q := ((bv_unsigned dst + k) mod 4)%Z).
    pose proof (Z.mod_pos_bound (bv_unsigned dst + k) 4 ltac:(lia)) as Hq4.
    destruct (Z.eq_dec q 0) as [Hq0|Hq0].
    - (* [comment removed for export] *)
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x120)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 (n - k) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy_x48 D_memcpy_x48.                        (* [comment removed for export] *)
          stepb_tk F_memcpy_x4c D_memcpy_x4c ltac:(conda).        (* [comment removed for export] *)
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (al_finish r1 ret k Hret R1 R11 R13 R12 Hk) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
    - eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x50)) : word) (MK k) rom)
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
      msteps RSEGS (mkst regs ((waddr! (AddrP.f_memcpy + 0x18)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    induction i as [|i IH]; intros regs ret k Hret H1 H11 H13 H12 H14 H15 Hk Hkn Hal Hi.
    - (* [comment removed for export] *)
      pose proof (u64_range src).
      destruct (Z.eq_dec ((bv_unsigned src + (k + 1)) mod 4) 0) as [Hz|Hz].
      + eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x48)) : word) (MK (k + 1)) rom)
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
      + eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x48)) : word) (MK (k + 1)) rom)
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
      eapply (runs_trans RSEGS _ (fun r => mkst r ((waddr! (AddrP.f_memcpy + 0x18)) : word) (MK (k + 1)) rom)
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
      msteps RSEGS (mkst regs ((waddr! AddrP.f_memcpy) : word) mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
      /\ keeps regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_P6Memcpy ()) [] "#-+Tp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1!s4%9O1S1:O1S1;O2S1<Q1;g003Lf0O1g004RS1=!s:%4lS1>f2g0063S1?Q!t>$6VS1@!t%$g0074S1Ag007PS1BQ15Q!sA&O2dO3O2f1O3Q!st$Q1>f3Q!sj$!sJ$2Q!u8%CO1S1DQ1AQ!sf&D!sa$S1EO2p,3dst!sh/4!sh-1!sh$O1S1F!se-F!se&G!se$src!se/5!tO12!sk$!vB&HO1S1IO1S1J!su-J!su&KO2g0083S1LQ1:p,1nO2O3g008YS1M!t8&1g009eS1Ng00:@S1Og00:\S1Pg00;:S1Q!sa$!sQ$2S1RO2S1Sg00;dS1TQ1Rg00<@!tj'!td&U!s6$!wx$VO2S1WO2S1XO2Q!tC$dstO1Q1NQ1OQ1PQ!t/'dstO2S1YO2S1ZQ1TQ1YQ!s`%[!u=$<]S1\!xP%=9S1]Q!yV&!y8+^pB1000S1_g00=[S1`p,4mem0!t'%p,2bs!uz$4S1aQ!sL$>kS1bQ1<!s%$Ng00?ES1cg00@NS1dg00B<S1ep,2fxf:!wM$:!wM-!wP%1!s2-!s/22Q1I!tl%!tp%f!s,%gO1S1h!s;'i!sF'Q1AO3S1j!u+,romO5Q!tO'0f9f1!s<'!x5$CCS1kf:f0O2O2i205regs'pB0120O2i211o!s3$1g00DOS1lQ1;!x9%!yq$!yw'9!yw'F!tQ&mO2f0O3i221b!sg$2f3g00DmS1n!sf'PO2S1og00F0S1p!yb'O6!s},8Q1GO2Q1oO3Q1lg00G4S1qp,1nQ1q!sM,:!tL'J!tL&rO2Q!zo$f0O2S1sO3i231z!tW$3!tW$GRS1t!so%!tU$ug00GoS1v!xM$!tS09Q1K!sv'Q1uO2S1w!vZ$HPS1xg00I0S1yQ1R!xF$7O1S1zO2S1{!t%$g00IPS1|!sv$qQ!s<%3S1}g00J0S1~Q1}O1S20O2Q1|Q1}Q20Q!yh-Q1cQ1d!x0+=Q1jQ!zU7Q1PO4S21!xb6<Q1`Q!s@$!{&222!xz,Q1kf=!xu%!xl'f0Q1}Q1xQ1y!|X$zO2S23!uL$Q!uG+!s7%3S24Q1~Q24O1S25!sG%24Q25!uB>@Q1jQ!u$,S26!u'-?Q!tl3@!tl1S27f0Q24g00JIS28Q1dQ26!t7$!sk'!|}=1!s2-f!|l+29O1S2:!|~-2;!yh%2<!tw0=i241r!tX$4!uQ'!yE'0!#6j,3!}I'2>O2S2?f@O3S2@!sV3m!{J&S2A!sq<1Q1HO1S2BO1S2C!s|&DO2Q!|^$dst!{/%2EO3S2F!sm3!{w$wO3S2GQ1kfA!{~$2HO2!s$%S2I!uC%S2J!v`0f@!wM-i252r!wF%5S2K!wZ$O1g00KZS2L!xT;A!xT3MQ2=O3Q2IO2i262r1!sx$6g00L4S2NQ!s%$f@Q2Dg00M=S2OQ1>f@!vE$S2P!v+'!#8w$2QO2S2RO3S2SQ2D!sP&!vT%D!vD&TO2S2UO3S2V!vo11!so/WO1S2XO1S2Y!s^&ZQ2OQ2UQ!t2%[O3S2\g00NFS2]!u[&!zq,Q2\Q!y<2^O3!wN/!sH$!xv$_f?O3S2`!sD3!uX%a!xz&b!sc4DO2S2cQ!xR%d!sd4rO2S2e!xV&f!we$Q2\O2S2gO2S2hO2S2iO2S2jO2S2kg00NaS2l!u>3N!v`+!y~$!#>P%2C!#>P$2mQ2RO3!|i41Q!#9}+S2n!s_':Q2n!s_&o!v;0pQ2^g00OjS2qQ1]Q1;O1S2rg00PDS2s!s6$O2S2tg00PfS2u!tl%1d!#3=0g00R7S2vQ2mQ1G!td$0Q1IO1S2wQ2Q!tU&!s2$!tU&xQ2RQ2og00SUS2yQ2qg00U3S2zg00USS2{O2S2|g00V3S2}Q2|Q2qQ1;Q2RO2g00WQS2~Q16f0O1Q16f1!#?p%=Q16f2O1f1f0!#BZ%qQ1Qf3f2O2!s/%1O2O3S30!#?L$!sI,2f1!sI%2f0O2!sc&6f3O1!sA$3!#?|%31Q3!s\%6f4O1!t$$!sB&g00Wof2!tJ%f0n20010!s#$12!s-%0i272b!}t%7i282b!}-%8i291n!s1$9S32Q!uR431pB1127!s+$8!s+$9S33f0Q1:g00XSS34Q1j!#8m$3!#E@$:Q!xp$O3S36!v\$q!xu$!uh+Q1:Q35!uj$!s1$6O2O3dO4S37i2:2H2pB212:OBS38Q!z`%!z]+SQ36!y`/39!sB/!zU61Q12Q29!#7|+O1S3:!z_,3:!y0%3;!s}0<Q2^Q!z=$Y\S3=!z='!tO2g00ZlS3>!z>$!#3b$P!#Gm,P!t%&?!zX&2BO1S3@!#:10!tu%8!to1A!sl&3@Q3A!sl&BQ3;g00\JS3CQ!za$]hS3DQ1l!z^%!#Bq%!{0$_FS3Ef0!~z$NfAQ2DQ!#6G$A!#9f$2QO2S3FO3S3G!u0/O3S3HO2O2S3Ig00`MS3JO3!#CI$S3K!t:&1>f@Q3HO2S3L!tD+Q3EQ3Ff0O2S3MQ!s]/N!s]'!#Az$PO2S3OQ!s=,o!sj02Of0!tn&PQ3OO2S3Q!su0R!s^$qg00`mS3S!y\&!t'$g00aKS3TQ1R!t6&UO2S3VO2S3W!s{&X!#Dk%!vF$ahS3Yf0!zH'!t<$ZO2S3[!tA,3S3\!tA%Q3U!sc+Q3YQ3S!ty&Q!s[%]!s[0^!s[&1P!s[2Q3!#9L%3_!vM%`!s^0a!sU$q!#3]%!s[$!~8$2S3b!sO$!|W%!~{%S3c!#3V-!~a%S3d!sa,2f1O2S3e!t2&!#3R$fQ3c!sI,3f!x`$g!sI-g00bE!tE%!#3W:;1m!u%$;!#3E&h!u/&3fpB1!s>$!#34$if0Q3_!u~$!v/%y!vg$zO2S3j!v:&1qf0!#Dy$3k!v#'lg00beS3m!sU,n!#OZ%!xF%o!#Oh&!sB$p!sB'jO2S3q!u>%!ug'rQ3m!#FE'3sQ1ZQ!sW+23O2S3t!sW1u!sW$R!sW&vQ1S!sW,1{O2S3w!sW1xg00cVQ1UQ1!z-$yQ1T!sS$UO2!s^'VO2!s<'WO2S3z!si1{!sN'!uT$|g00d>S3}g00dZ!t#%!#8^$!wF%<2Ha!vI$<S3~Q3|Q3}!sf'WO2!t$+12<S40g00e>S41!vi+42Q1~!#79&z!wA%43O1S44!s<&3UQ3Tg00e_S45Q1zg00f<S46!si,7O2!w4$!yn+48g00fYS49!sK,:!uh'!s4$;Q1NQ3qQ1TQ3!#9+$!ty'S4<g00g@S4=!sc,>!sc$!tm$2S4?!{z$!s7$3j!vt%3j!sB$!sk,@g00ggS4A!sk,BQ4!#=$&47!u`$!sS'Cg00hMS4D!sS,E!sS,3jQ3U!sS,F!sd$!s=$1qQ41!y4+4GQ!vS+1RQ3TQ!vN$Q46!sI,HO2!yM$!su,IQ49!sF,JQ!v9&w!uW${!v9&S4K!sV'LQ4=!sV,MQ!v+/1{!yz&{!v+2NQ4A!s[,O!v#-H!v#0PQ4D!sN,Q!sN,1{Q1R!sN,R!s_$!s=%!uz%!|a&4S!uz-Y!uz1!sI'TO2!|z$!su,U!uz$!sF'V!uz'tQ1TQ23!uz+W!sV'X!uz$!sV'Y!uz023!uz%!#QZ%!uz,Z!uz$!s['[!uz-T!uz0\!uz$!sN']!sN,23Q1Y!sN,^!s_$!s=%!#7L$ZQ1[!#4s%?!|X&_fS!s>'NQ1SQ1X!sG&C!sG&`fX!s>%p,3Hn0!sM$OQ1P!#_K$S4aQ1T!#WH$WO2S4bO2S4cQ1NQ4aQ4b!ss&!x3%S4df0!s>%fUf:O1!#4X'f>!u},efUf7!sB/F!sB,f!#@]$fiO1Q1^p-0Q!#9y%!s%&g00i3S4gg00iSS4hg00j?S4ig00jkS4j!sI%kTS4k!s1%l=!s-&^!#dF%S4lg00m<S4m!s@%meS4nQ!s%1g00nDS4oO1O1S4pO1S4qO1S4rO1S4sO1S4tO2S4uO3Q!tB$Q!ss$Q4sO2S4v!s:1rO2S4wQ!t_$Q4l!s='pO2S4xO3S4yO3O3O3Q4i!s_1nQ4tO1S4!xt${!sB'!sm+vO3S4|!sY1qO2!sd-o!uf%}O3S4~O3O3g00ncS50!s['}!sS'oO2S51!sG$oOS52O2S53O2O2g010;S54Q4hO!sF$10[S55!s5$g011;S56Q1qQ!s+-g011YS57Q1qf5O2S58f5g0127S59Q1qO1O4f2Q!s2,1!sc'!sX$3O2S5:f5!s5&4O2S5;O4O4g012US5<!s]$g0133S5=g013WS5>!s;'4BS5?g014aS5@Q5@g015AS5AQ5=Q!sL&Q5?Q!sB$Q5Ag015aS5B!sB:6ES5C!sB;iS5D!ud%7TS5EQ1q!}f%5Fg0187S5GQ!s<&PO2S5H!u8$8^S5IO7O6S5JQ2sQ5@O1Q!t29Q!t,'9>S5K!so$!#he%2S5LQ5Gg019aS5M!sL%:DS5N!ve$FQ!sU&8O2S5OO3!s6'!vj$PO3O4Q!tS$8S5Q!tS,!v?8!s=<!u%>Q5Hg01:gS5RQ5F!t;&S5S!t9'g01;NS5T!vw:<2S5U!sB7f!vU$V!tJB!ua%!y\$WQ!tP1XO7O8!ug[!wuIQ!wU$Q5LQ5HO3S5YQ5G!s:'!wd12WO2S5ZO3S5[Q5W!w\0\!w\|<VS5]Q5Y!t;&!t6D!swAQ5]!v~/^!vAJ!s^%W!s^+_O8S5`O8S5a!t_aP!w4$H!t#+b!uVgL!su+c!uVJW!tU2dO8O8S5eO8!s$%g01=!t^-AO2S5fg01=_S5gf0f2Q2qQ2zQ3JO2S5h!#M4$g01>Qf0f2O2Q3JO3dg01?!#@s$Pf1O3S5iO4S5ji2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#Yz$@i2A4__x!#Z<$Ai2B4__x!#Ou$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__p!sl%E!#=L4Q43g01?\S5k!#>#%5l!#>w%2!#C$'f5O2f!#Bs,!#Bb$f7Q1Tf2!#6Z%m!#>h&Q!sg'Q3Tf4!#6b%n!sr,6O2S5o!#9D$p!#Ah'5q!#K^%5nO2!#?f+5O2S5r!sJ%!t,&!tk%6!#@d$5s!sO&!s|$tQ5s!sR/!s+>12@!s+$A!s+$B!s+$C!s+$D!s+$Ef0!t$&OO2S5ufIfPfHQ1RfOfNfTfUfZf_f:O<i2F7__arith!w~$Fi2G3rom!s3$Gi2H7__sat15!s7$Hi2I!s7&6!s7$Ii2J3H2!x8%Ji2K3H2!xS%K!#S`$!#S^/!s/&i2L1a!se$Li2M3H2!xM%Mi2N1H!s1$N!sc?O3H20!sM$Oi2P2H!s2%P!sY=!t9$6i2Q2q1!s2$Qi2R3H19!s3$Ri2S3H18!s3$Si2T3H17!s3$Ti2U3H!u`&Ui2V3H!u~&Vi2W2r!t#%Wi2X2q!s2%Xi2Y3H14!s3$Yi2Z3H13!s3$Zi2[2H!t@%[i2\2H!t?%\i2]2H!t>%]!s+$4i2^1q!s1$^i2_2H!tN%_i2`2H!tM%`i2a2H!t4%ai2b2H!t3%b!s+$:i2c!wk&!s=%ci2d!s7&!sZ%d!s+$H!s+$Ii2e!sC&!tT%eQ3_g01@9S5vQ3UQ3sQ3uQ3vQ3xQ3yQ3{Q3~Q40Q4GQ4IQ4JQ4LQ4MQ4NQ4OQ4PQ4QQ!#MZ2SQ4UQ4VQ4XQ4YQ4ZQ4[Q4\Q4]Q!#K0:3ofK!#J{23ofP!#Jn/!#JK-3o!#J>'Nf:O1Q4efNf7O1Q!#Ip'aO1Q1^Q1qQ!#EL%Q!#EE%!#D@%1O2S5wQ!#D7%!#8$;_!#:'OM!#7_&HO3S5x!#<z'Q5fQ5j!w7$=!s+$>!s+$?!#6,$S5y!v,$!}x$0O2S5z!#3f%3Tf1!#4C%{!#XP/@S5|f0Q1Rf:O!#h+$FS5}!s/$G!x]/!t/$S!s+$T!|ABL!sL$U!}HC!sF$V!};HW!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!{l&!s+$^!s+$_!s+$`!s+$!#3>$!{O&!s+$c!s+$!{90O2S5~O6O!{e%:Q3Zg01AKS60Q1P!xl5!#JO$!xg,!xEF!#<r'61!x8;!#]?&PO2S62f!uw%F!|Q0!tXdRg01BS!s4$!#J0$UO2S63Q1:O3S64!#Bk&!tp;3z!te'i2f6!~c$!s6%fi2g!s6%!#6/$gO3S65O6Q3WQ60!~t~!~tDJ!~t6O!~t_`!~t%!|9~!|9~!|9e!x7~!x7>1TQ3U!#[=$66!xB566!xB>66!xBK!#886!#8-D!#HPBRQ!|g+S67!#8[Ix!s^0!#8MC68!vM$Tf0!vC&9Q1TQ5{!#im2@S6:!#8C$9O2S6;!sk$F!s+$!#8C~!#8C~!#8C\3S6<O6!#u>%2OQ3V!#t1$6=O2S6>g01C6S6?!s>%!#7-PT!#OK[E!{d$!tU$@!#75'!s^?6@!yA1!#7d<!#d}&!#wE$1TQ2Q!y6$O!#9c'!s+$!#No$gS6AO3S6B!$=O$!#y~$6=!#x^$6CQ3JO3S6De!sC,2OQ1o!u1&E!sN&F!sN&GeQ2Pf7O6Q3Lg01DHS6Hf@!$>T$>Q2S!#|$$6Ig01ESS6Jf@Q4gg01FfQ16Q15O1S6KQ1;O2S6Lg01GFS6MQ!s9$Q2DQ2RO4Q54Q6LO1S6NO3S6OQ3HQ2tO4S6P!t4+2DO2S6Qg01GfS6Rf@Q6O!sf%!$-S%2rg01I8S6S!$-^&O2O6S6TO6Q32Q!$'k'1IZS6UQ36g01JaS6VQ3@Q1?!$$&$Q1AO3O2O2S6W!$&]%3:!$#/$6X!$+'%3:!$+'16W!$+''6X!$+'%!z~%S6YO@!$'z46X!$&{-6Z!$3u,!ua$mQ2UO3S6[!$=J62Q2:O1S6\!$&='6]!$+-+6]!$&=$6^!t10_!$+-&1KIS6`!$+--!t[-g01LZQ2mQ1EQ1?Q2wQ!$+-'!s2$!t%&aQ2UQ6^g01N:Q2|g01OZQ2|!$'@&U!$%6%1;Q34f0Q6V!sd$!sv,!w$'b!$'H$2TO2S6c!#~p%2!sm5f0Q!sE-!$4-%UO2Q34!sM$PO2g01Q:S6dQ2U!zX-2TO2Q!zP$6OQ2T!yj$O6S6e!y#-Q34Q6X!#Up$6f!w7&!vp$O3S6g!xb&6]!xb3f!xb,g!xb0OBS6h!xb3VQ6g!wW0i!xb0!$<y&2Y!$9Z,Y!w5&jQ2[!$9Z7!xq/k!xq-k!s_&l!t@0m!xq%Q!$93+!te2g01REQ6jQ1EQ2xQ2[Q6lg01Se!xR%UE!xR92O!xR22Q!xR+Q2OQ6c!#3_%n!x13[O2!wo$V!wo-4gQ6LQ!#3#/UO4Q6OO3S6o!x3,!x03g!x0&p!x0'k!x0&q!x0'k!x03p!x0,q!x04r!x03\Q6q!vn0s!sB/!$86%;!$>$,;!wL&t!s\-!}<+Ve!wK,!t$0g01X5S6uQ6jQ!$6#$!$5w/!$Hy-!s8'2X!$6'-!y%,v!$63+6v!t[&wQ6tg01YUS6x!xE%[5S6y!xE'[!$4%-!$6-&Q2NQ3GQ2D!}<$Q2ZQ6nO3Q!$5o%6z!$4<,!sn&!$5]16nf0O2S6{!$4f-6!yb'3OQ!s2'!$I2%!$5%&Q3SQ1Y!yT&}Q!$3}'!$3H16}!t,%~!$3=,Q3hQ3if0Q6}Q!$0w'23Q3l!#G'<!#FYK!#GUL!#|<18!#a@$70!#X?4!sG%<!sG&1!#XL=!sP%A!sP&2!#GG1!#bm'E!#{U'73!#GZ%!sB+?!sB,4!#Y#D!#GmD`!#jACd!sH,dO8!#G:B!xj$!t{'1O2S75!t~'!$W1$q!#Xg$3S77!s6&2!s6&8!#dk4f0fHf3fTO3S79!#Ac,!#Of~!#Of~!#Of\6}Q5vQ1Y!#Oo~!#Oo=Z!{]6Z!{P?Z!#`v^!#`lO_!zQG5zQ!zG'!yp'Q1Y!$,k$212FS7!wA%!#_j~!#_j~!#_j^7;!#_j/Q65!#N],!#7~%2QO2S7<O2S7=Q6?!s<+Q6AO3S7>!#Ku-7<!#KM$7?Q3JO3eQ2Uf<O6Q3LQ!#KE/\!#KE$7@!#>}8ZQ2[O4Q6oO3S7A!#Jv'7B!se+2ZO2S7CQ6Rf@Q7A!sY%!#Jq'Q!#Jl%[!#Jl%7D!#?a4!$'9%7EQ2<!$OF&;!#?S17E!#?S'2<!#?S0@g01\US7FQ1dQ2^O2O7!s$'Q2]Q2`Q2j!$J9&>f@!$Y+$7G!#GD,f@!#<D'7H!sQ%f?Q7H!#BF$f?O2Q7Gf=O6S7IQ2_!vH%7AQ2>!#G8&7J!t9$bQ2i!#>I&P!t/-Q1o!t0,!$Ld'oQ7K!#CQ%1oO2S7L!#P7%S7MQ2a!t5+1m!t5+N!t5$dQ2h!#I\72E!t5,O!#>Q/!s52!sZ'!s5%f0!#E00!$oc&Q2EQ1p!$p0&O6S7P!y]&S7QQ2c!xb,DQ2U!xb4UO2O2S7RO6O6S7S!u1$fQ2g!wS/1rO2S7T!vJ0w!u;,U!sR'wQ7U!vJ'wO2S7VQ7Tf!t#$WQ2e!vJ,r!vJ+X!w-,1;Q1kfAQ!$aF'!u%$3PO3!#Bt&S7Y!#Bw&!$g;%2!vO4!sh56E!sh$f0O3S7ZQ2Z!sz$!sg'g01]^S7[f@!$bd,!sZ$S7\Q2D!$w?'2ZQ7<Q!sO$!s?-!s7$!sZ'g01^nS7]!$dR$1`?S7^Q2Dg01aUS7_Q5hO3S7`O6Q7`O6S7aQ7^!s~$!sA'bO6!~a'!y{'cO4!s$%Q2ke!s-$1<Q2IQ1!$fl,1!|=&dfAO3S7e!sC2!$h;+7f!s^3D!yW$O3S7g!s\3!$gg'7hQ1kfB!#@2$iO!$ge$7j!$lU=3!$dF0!$h',C!$h',S7k!$lU$Df0O2S7l!wZ&5!$nF$!tY'3!uT&mfCO3S7n!tv04!uT/o!sA2!uT-p!s\3!uT,qQ1kfEf4O2S7r!uT's!sV05!t4/t!sA2!t4-u!s\3!t4,vQ1kfFf5O2S7w!t2%x!v`>7!v`<G!v`0y!v`%H!v`%z!v`97!u5/{!tr08!u5/|!sA2!u5-}Q1kfIf8O2S7~!u5$80!sT09!so-81!sA2!so,82Q1kfJf9O2S83O2S84!u|>;!u|<K!u|/8!$s5%L!u|$86!u|9;!tp/7!tp0<!tp/8Q1kfMf<O2S8!tu$:!sR0=!sR/;Q1kfNf=O2S8<!u?>?!u?<O!u?0=!u?%!#{i$8>!u?9?!tP/?Q1kfQf@O2S8@g01bgfAfQQ1PfPf=f9f5f1!#G/~!#G/=NQ62Q4aO2S8Af\!#G:28Afa!#G:;8A!#G:Cr!#G:i!#j#861Q5_O7S8B!#GYI!ud%75!#o30f0p,1nf5!#Gb&!s+$!#G_$I!s+$e!sk$!#G_~!#G_~!#G_6!#GY/!s+$eO9!|$>BQ6tQ1;e!|+9RQ1a!|+,C!|+%B!|+%DO!$~W'!t->C!}0<S!t&0E!t&%C!t&%F!t&'!t$>D!t$<T!~20G!t$%U!t$%H!~21!s~6E!s~<U!u$0I!s~%E!s~%JO2!sq5F!sq:1fV!sq0K!sq%Ff1O2S8L!uk>H!${818M!tn-X!un0N!s{%Y!tn%O!un1!s{$!sc-3fX!t`0P!sc%If4O2S8QQ!%#S<K!vM<[!t]0R!sx%\!t]%S!t]'f5Q!$}q'!sa'J!sy:5fZ!sy0T!sy%[f5O2S8Uf1g01d@S8Vf[fJf5f9f0O5S8WO4O4i2h2K!tB%hi2i3RUN!s3$i!}Z'1!}Z%1!~$2:!tu&!sL$i2j1xn201!sQ,12j000i2k1e!||$ki2l2K!$>~$li2m3R1!tD%m!~k2!t74i2n3R1!#IL$n!sS+1!sS;o3R1!t5%o!sSEp2R!sR%p!sRC!s+$6Q!#Fc%!zF<2!xd<B!wi0XO3Q!~++!#7D06eO8i2q3Hd!$H7$qf0O1Q25Q!%2wN!#hv'gO1S8YO1O1S8Z!#ho,8[!#ki$8\!|E0]!tA$!%2h&!%2>$!%2%$!%1@$2GQ!#?[-0!#Tp$8^!$vN%23O2S8_O3Q!%1H+O2S8`!s}&!%0y'!|G62MQ8]O3Q8`!v5&6Q2\Q!%-^9!u,2aO3!tl$`!s+$b!s+$d!s+$!#Jx,7CQ8_O3S8bQ2gO2S8cO2S8dO2S8eO2S8fO2S8gQ!%,]'2pQ8aQ2tQ!$~8'39Q3<!s;'!$|v:Q!$|q$3?Q3BQ3;Q3CQ2|Q!${b-!$zZ'3L!$yp+!$y|1!#kM+XQ!$xA-!$wp-3a!#k0'!$u%-3jQ3lQ3nQ3r!#BA<2Q48Q4:Q4<Q4>Q4@Q4BQ4CQ4EQ!$mr2!#Bk~!$hi6!$h\3!#B`-!$h+3!$gq'!$g^C!tq$gQ4h!$e<,!$eg1nQ4zO1S8hO2S8i!$fX+!$eP'uQ!$f%=8hO1S8jO2S8k!t/4{O3S8lQ!$e[$Q!$e0$!#DQ&O3!#DS+!$dy2!$Fq%6O2S8mf6Q!$do/;!$dj-:f6Q58O4O4!#E>C!$a&[S!#EwB!$`F98O6Q!$_cI!$^8[!$\jP!$a[$HO2S8n!$8s&8o!tnF!$]7D!$gr7!tcA8n!$[w/O6!t3,!$[z'!#qpD!s+$A!s+$B!s+$C!s+$Di2r4__x6!s4$!%Cr$E!|-9!$Z2,!$Y&+!$Y|%8Q!$Yr6!$Yh-7!$Z\1!#sL'7O2S8p!s<&!$M5'!%3[$S8q!$Z#$5!%%'%S8!$Y~%Q70Q!$[t&Q7!$Xu&8O2Q7!$YnD!s+5!$Z$Br!$Z-'!$Y|%A!$Y~03fZf\f_f:O?!w;$!#tv:J!s+$K!#MLGM!s+$!#MLBO!s+$!$Y-C!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#nW~!#nW,!s+$eQ3_Q!$OJ1Q!$Kh'<O6Q6>Q6BO6Q6DeQ!$:N/!#n&+6IQ6PO6Q6QQ6TO6Q!$7?,6ZQ6_!#=%%!$1p'6iQ6m!s;'!$+{&!$+b68[!$+b+8[!$',$8s!#CG-!sk$g01eR!#>,+!$+b/Q!$+]'6wQ8sQ6xQ2|Q!$'\76zQ2{!$'4=6{!sF-S8t!#>X+!s2'!#kH/2zQ3Q!sX0u!#>@%6}!~-$!sI%[!sI,3S8v!#>}+!sI+6~!sI-!~k'N!sf'b!sC$Q1~Q3cO1S8!%31%!s7$dO1!sM'e!sj&1!}y$xQ8w!s@'g!s@-g01fb!{/%!%71:s1y!tX$s!s+$jS8!$YX$qQ8x!}X$s!s+$jS8z!$,841q!te$kO1!uf'{!$,I~!$,I=~Q70O1S8|!#|e5~Q71O1S8}!#|m>~Q72O1S8~!#\a1!$,#'!$+l~!$+l-!#:m9dO6S90!sd+90!$,0H76Q77!#7},8!s2+S91!#7X4Q!$+c~!$+c~!$+cl!#}s77=Q!#}I,7?!|q$!#}>77@Q7BO6Q7CQ!#|-26UQ6qQ!$Gj-6v!$Ch+92Q8\!#|A%8[!#|A192!#|A'8\!#|A1Q!#|<$8a!#|<58fQ!#{5'8eQ!#z2'8dQ!#x3'8cQ7XQ2]Q8b!#x?+!#6F'1;f0Q8_!#6E0!#z81Q3P!sI0\Q!#5k-1!%I4&3SQ1Yg01gCQ1:Q2Q!#Qd$Q1s!#5b'!#y'%!sT$6}!sD$23!$1=~!$1=EJ!$1=5O!$1=^!$Y{%!$/f~!$/f~!$/fd!%jA'7<!yM$!|V+!|B'!#{4+O4Q8g!#{6'8`Q1NQ!#zw$!#zb$!#zM$7hQ!#Xt-1!#Xt$93!t+$Q!#zJ&!#gF?3!#X10Q7kO3Q!#z%1!#yj$!#yU$!#y@$7q!tG04!tG&4!tG&r!tG,NQ!#y#$!#xj$7v!s^05!s^&5!s^&w!t}D7!t}3yO3Q!#xF1!#x1$!#wt$7}!t?08!t?&6!t?&~!tu,!#w[$82!sV09!sV&7!sV%83!tmB;!tm285O3Q!#w71!#vz$88!t70<!t7&8!t7&9!te+;!sN0=!sN&9!sN&<!t]@?!t]3=O3Q!#vU18?!t/0@!t/&:!t/&@O!v01A!sF&;!sF%1kfRfA!#n@A!tS1!#c1+S!%no3Tf!%no+!#xD1C!tG$!tD+UfDO2!%G0'!$`?DS!$^t;4;!$^\&S9<O3Q4Wg01gifFfVQ1PQ23fUfBf>f:f6f2!#Cl~!#Cl68pQ1Tf7Q1zO2g01i@S9=!#;g$f8!%p>&O3Q!s;/UO!%X;&8Q2Q!#<S$fB!#R4%9O2Q1Tf:!sw$Q!#8='!sf+<!s{7<!s{/<!s{,e!#8p2!sX+@!sm7@!sm/@!sm,j!#9K;!sa+E!sv7E!sv/E!sv,!#9~&R!$LZ0I!#VS&fR!$LW0C!#j5'!#:F${!#Ff^X!#FfC_!sHC!#Fl+g01iZS9>!#[/T!%8$%!$xR$!&06&S9?!$h@&!sz]63!$i+G!sS&!$iY&!s$$8!#I1H!$oL$zO2S9@Q75Q91!xb,3!xw73!xw/3!xw+!#Z<:f0fLfAfBfn!#Dz%!#Ik%i2t!%-v%!%0X$ti2u!s7&!#J;$u!tr$!#Xt$R!#@5GS!#@5GT!#@5D!#A%':!#@[M!#Y|$!#@a:!#@[-!#@m$!#@a:!$'2'212!%<{$u!#El~!#El65zQ9@Q8A!#4w'2O2S9AQ1Tf!%XA$S9B!#4}+8A!#4J48A!#3o=!$0?,!#3<1B!y^'S9C!#3?2J!#3?;!#3B6!#j\$!#:6$!%PX12O2!%Pv-S9D!#j{E!#3NC!#hmFP!#hb&9E!#TOZbO6S9F!sd+8B!#giL!vI'zQ9A!~&,PO3!#T[,GQ!$2z$!w9%3O2S9H!wZ,I!~=5!#eS$f0fE!$3C$!~G$!%;,$!#U4-!{/&!~1~!~1~!~1wO!$<o>GQ8s!$3m<W!$-:,!#B}$Gf!&3@/!$/x?!#DM:X!s|1!#I\'!$3[>I!st<Y!$%N-9J!tu%Zf0O2S9KO!$3[BJ!s~<Z!ur4J!s{%L!$3X6K!sn:1f[!sn4K!&$r$!ub<M!$$+19!$3R-]!#H&3^!#H&4!su$!s]-3f]!tT4Nf4O2!$3F=P!v8<`!tQ4a!tQ/!$3@6O!ss:5f_!ss4`f5O2f1Q8Vf`fOf5f:f0O5O4O!$-M$h!s+$!$2}B!&A`$5!}8+!$2x3!|&$k!s+$!$0j$li2v3R1!%P]$v!t,B!sY%m!t,7!sL4n!sLHo!sLH!$3,M8`!$3,?!#PO1!$2nA!s=$qf0O1i2w1sn200112w01021112k1112!#B&$wi2x3Hs!wr%x!$3A$0Q1x!&DO'!&@~'!s8'3S9NQ1~Q9NO1S9O!sH%9NQ9OQ27f0Q9N!$4$L2Q!$3k/9!&'M%9Q!|^0R!tk$4Q2J!$2oB9R!&<M%!vv&6[!$2o76[Q!t12SO!&:O06[Q2>O2f?!s>5!$Q:'!sW4!$NU&!sX4!$LU&!u2$Q6!$b~$!$5A$9T!$3G/9S!$3G2!u&'!&2@5!$7g-hO1S9UO1S9VO1S9W!vr,X!#uI+9X!#uI$9Y!yc/!tB$g01j>S9Z!t;%!$4S@9Y!$4S51!#tR'I!#uL@3M!#tr-9[!#uL+!s2+1oQ!#u2'3XQ!#ts'!&-A/]!#u>-9!$ye7`!sI0]Q8yQ8z!$5T48{!$5T&!$5N~!$5N'!#GE+!#s35!#s'?!#r{,Mf6O1Q4e!we%!#fR%!%_,6!$4p1!%r\'w!s/'xQ51O3S9^!$4U1!$4s-!sb+!$4N'}O3S9_!$52%!$4MH!#HA%!$4645!$46J!$3l[V!%g,D!%lf-9`!%lf~!%lf&L!%lX,[Q!%pu/!tI~!tI$!%m{68nO3!%mm0!tT[!$6X+9E!slE!#Kz,!sw;c!#ym1S9a!$58`!s+$!%hD7;Q1Nf6Q9!#P~'!$5:+3Q3TQ5of4!$4a,5qQ8rQ5s!#M?,bQ5tQ9b!#XD7!s+5!%fnL@O2fAfHf@Q1RfGfEfFfMf2fVf9O<!uj$!#{z1!%RA~!%RA~!%RAN_Q!%cQ%!#XN]1!%W',C!#7523ofH!#75;!%W',F!#750X!%Vz%yQ5|Q!%N|&S9!u:%!wh/Z!s+$[!whH\!whH]!whH!w>ZO2!$7?90!wLoB!wL6G!wLVW!wL%!w=~!w=~!w=/!vxi66!vx566!vx>!%Z/,!vx968Q!%WM&8O!%/~&9d!w5~!w5~!w5,O3!$?M,!$;9%CQ2{O3S9e!%SO&6F!s8&f!$?iG!%,]036!#d[%g!#IK%9X!#Lh%h!$0P%9XO!$0P1gO!$0P&9h!&V3&9i!u:%!%Q-69h!#Tp5!&V#<1Q12Q!$[@$!#NP-j!#J\,j!#J\%k!#J\3!$X+1!tI-g01kNS9lQ1K!%Fa5!%FL&S9m!%F>+9m!t6&nQ9kg01llS9o!%F>$nJS9p!#JC%7T!$Xg/!#J~+E!#{f$1rO2f0!&%2%!yE$2S9q!#K4,!s2'1w!sc/f0!%4:$9r!%Fi2qQ1u!%En;1uf0O2S9s!%En61uQ1P!}{i!y%&u!#T8%t!#:Q49t!#:Q=9t!#:QA1!#jS=9Df1!#j<-u!#j:e!#DqC!$TKL7O2S9v!#I:'wO8S9x!tODd!#k6Z!tf?9v!$TN1S9y!uHHg01ohS9z!uS$!%yS%9{!&2<09|!#F{N!x@'zQ3pQ9H!#E|&}Q78!#FV%4!#lY2!&Ry't!&/N&:!&WF%:1!#FIFf0f@p,1nf4f2fKfNO!$Py$!#Ev4!#8f~!#8fw!s@%!%A%11wO2S:2Q6!~G$!~Di!%yX$uO2S:3!#=L4:3!#=L=:3!#=LA!~A9!~+g!|}E!{mJ!~7&9{!#QB'S:4!#t|U}Q9G!vk'tf!&R{0!z|HM!#t`5!#Dq~!#Dq~!#Dqe1TQ1u!%th$:5!zV65!zV?5!zVE!$1_Ud!ygI9{!%x/0:6!%W>Gk!ui$t!&0i%!%wL3!%/?%JO!%/?4!#Fx~!#Fx~!%NU,1w!#AA$:7!%NU%!%FD$!#Ff7!%kJ$1r!%kJ,!%F]'!$PR19h!$PR/9m!$PR+:8!#G6&j!#G6$:9!#G6&j!#G61:8!#G6':9!$P`2!#G33:9!#G36!%q&'9P!#Fe,!%o`%::!#Fe4!%p[0!s{-g020K!%p[%!%pA$::g021jQ2|g023IQ2|Q!%nI3:9!#I}$:;Q9Q!u_'P!u_3;!#Io+Q!%i11!$SA%!u_+V!#o>0!$SW+Q2]Q!#nQ'2V!%Dy$:<!#oF32V!'&i$:=!%A]$:>!sE32DO2S:?!%>~$:@!sd4rO2S:A!%=+$:B!#oX$2VO2S:CO2S:!sd$EO!#m/&7GQ7HQ7IQ:<!yN&o!%Q`+Q2]Q:>Q:E!#m|&PQ7KQ7MQ:=!sS+!%P~'!sS$@Q:!#nQ'UQ7OQ7QQ:?!%Oa$6o!%Oa+!%ON$!sY$BQ:C!#Jp+7UQ7WQ:A!t-,!{'+!#nY'1!%Mu%7Y!#sn%!%N<87Z!sE+7a!%L=0!$P&'9T!%L:17eQ!%JpA!xO0!$OM:!%I-$7tQ!%H'A!ss2!$NC8!%F`$81Q!%EzA!ss1!$MI9!%Dt$8;Q!%DVA!ss2!$L_88@g024h!%Cp5!#;3f8AfT!$9t5Y!$9tF!#;$1i!#BX~!#BXS!$8%Y}Q!$7M?!#Ak+_!#Ak5I!#;U~!#;Um!$[10!%C8@::!$6I28CO3Q!%BpK!{J2E!$'Z-!%BP@!s`2GO3Q!%B0G!s^2IO3Q!%Ah:!sQ2KO3Q!%AHA!$&10:FQ8NO3Q!%A$7:FQ8PO3Q!%@`A!tR2RO3Q!%@@B!sY2TO3Q8Uf1Q!%?d$!s`$!$3XH!%?W/!$3X>012l!s+$!%?@C!s+$!$2}~!$2}=!%?+A!vU2!%>mCy4Hn0!'O|$yf0O1Q9Og026=S:GQ1tg026]S:H!$2Q$t!&}<&S:IO2S:J!$R$,:KO1S:Lg027:S:M!&~U'Q!$Za$K!$2i%!}&,!'G80:N!uF$!sD&!$3%911Q9U!#c\/:O!#E4%P!ss0Q!uF$!'K]02?fB!#AZ$!%?}?1!'[k,2W!t3%R!t3&SO!'K1%srcQ3!'+>$!uw'O2S:T!#Bb-!%@i'!vB-U!wT&!$2U,:V!tz,8X!wm%Q1kfB!$507!#3y+!v]0Q:QO3Q:V!xV&6!%gW'Q2NfB!';>+B!#DB%!'8T%:XO3S:YQ:SQ34Q:W!ty/ZO3S:[Q2ZQ:UO3S:\Q2m!si%2TO2S:]O3S:^!}o,:N!tk'Q:^Q!wV2_!#Es1:^!$6S$A!s>5!$6S8:^!$6S9:^!$6S-!s?1!wv$!w[1!sq&ZO2!uM$!w/$Q:^!wX/O2S:`!#K>%!uK-!vg%mQ:XO3Q!'I>/Q:_!&6_0!{C1Q!'Hg'2xQ:X!sb$yQ2|Q!'G~-:XO2!#Jq$Q3!&`2$bOB!#Lk1:Y!'C|0!s?/!$7n0!t_%!$7i,!sa1!$7iA:XQ1!&2m4fC!y],C!y]&a!y]&b!&2v'!$7w-:c!#H8&>fB!%x>$:d!t%/Q:bf0!sZ2e!#lE+!s2+!$8S=!$8<-!$7}?2qQ:MQ:LO2S:fQ1=Q:Mf2Q:LO3S:geS:hQ:gg027YS:i!sE&3!sE$!yO$qg028@S:jf3O1g028`S:kQ1PQ:KO2S:lO3S:mg029=S:nQ:M!t`$=Q:MO1Q:j!si%O1!tP$Mg029!&2,%Q:jf1!sI$f0O!'jL%:Mf1f0O3g02:?!#8d$!v<&!%/=&:of3Q!tY%!#Px%!s3%O2Q:L!s5$k!&b2%!sW'pQ!#7D$qg02:b!sI$!tq%qQ:GQ1qf!#9[$jQ:jQ:pg02;GQ:KQ:K!t-'KO2O<S:rO<f0O4S:sQ!ue$<4S:tf4O1!#`$%:jf4!#3D$ug02<Yp,1nQ!#8y$vQ9=!}=$T!s;+!uz'Jp,1nO3!#@K%OQ:I!'2\$!sF+Q:I!#VT&wQ:J!wU%=;!#aB%0!#4d-xO2S:y!t:+!tc$x!sq,k!s7'S:zQ:x!tC/x!#[^%!sO%!'>I$!tB%{!s^&!#\'$!#8>-|!yv$!$>o~!$>o4!$_^%|fJQ9AQ!$_J/}fX!#LT2!'@k&f@!uG%1f]!#Lc;!sR+E!sR'!#Lr&Qf6O1Q9C!#3E$fm!$?I&!s%%!y`&!s%8!%MMC8jO1S:}O2S:~O3S;!'2}&!%Lw'8!sb'8lQ51!$?M$!'4^8nQ:}O1S;1O1S;2O2S;!'5w0;1O2S;4!s:&;0Q!$@D2!t{;;4O3S;5!s=&:~Q!$AX$S;6Q!'4}&g02=]!s-%>F!ur$zO2!$B,$;7!t@'!t]'!sq+!%OT+w!t[+!t_%2!t_A!tL$8!su'4!t_&!t\+Q!tB+!v<+;2O1O2!sE'!sa-!tX28i!tX0!tZ6;6!t`,!uI>8!$Dm6!t%3!$D\1!s='!%R1A7O2f9!%R-0!sD-9O2f5!sD,!$E7-!sL-8O2f4!sj-3Q8m!$EPG!#zcK!'e+%2S;9!#hy&;:!#|4Z!%SEZ;O6Q!$FB~!$FB8!'8Z1CO2O3!$FU~!$FUH!w^,7O1!ta%!$FbN!$wG:!&aoYRQ!#~Z%OQ9?O3S;;O!$wlGZQ5GQ!sS+O7!tOX;;!&u9/!yT;<O6!#hA$!v8~!v81;9!v8-F!yJ$S;<!v8IO!v8$9!v8E!uc9=O6!t/H!t\'!v8G8o!{OD!t@?!%Z{%Z!uv'!wNC!$s8[!wYC!$/$0;=!t6+!$N=+O!%\[c!s+$ri2z4__x7!s4$zi2{4__x!$cM${i2|4__x9!s4$|!s+$Ei2}4__p!#Fj$}i2~4__p!#GW$~!#@1G9A!$OR%;Q1Tf5!'Su%!#Xv$!$OY+4!%]C+;O2S;>f6!$Oc-!%]k&8qQ3TQ;>!$P%/!#Ed-1tf!#Uh-;?!#EJ&f9Q;?!#Eg,;?Q1PO2f>O2O2!si+f7!#Y|$f8O2S;@!sc+;f7!sb&f@!s9'Q;@!&_u%!$PE$:O2S;!$w|&;f<O3!s?&!&F4'f;!$2_0!s<&=!s<3!s\$<O2Q71!s<+!s+n!%_VHz!s+${!s+$|!s+$E!s+$}!s+$~!$S4%!vK$DO2S;B!'VR%;C!uM&V!uM%!uD%!sI$DfEfLfXfVQ:jf_O1fD!#^6$RfKf4fIfJfQfWfYfZf[fAf`fcf9O!#h/$!#j?-!&/%$K!s+$M!#j?G!${4$!#j?B!$is$!$z`B!$U@$!$z`N!%`u4!$z`X!%`K/!s+$ti303z!'9H$3!tG%Yi313z!'9l$3!',P$Zi324cstr!s:$2i336heq_i!sW$33i345!s6$!s5$4!$UA+:hQ:gQ:sQ:mQ!#Q=%:uQ:vQ!#P4&Q:yQ:{Q!#Ne%!#sO`!#N5$3ofB!#N52!'9j$!$Q]3U!$Q]FJ!#Mo0e!$Q]5!yd%!%$L$U!ydHV!ydH[!ydH\!ydH!y:^!y,'p!x~-!s2$2!s+$!y>%4!$Vl,b!$Vl4!#Zo'1!#Zo$;EeS;FQ;EQ:iQ:g!#U&&jf2O1Q:lO3S;GQ!#ZF?of2!sV'!#YX'2!#YX&:qQ!#XX';HQ;GQ:tf3!#XS-!#8&%I!zK~!zK%A!zK6O!zK6T!zKVd!zK~!zK~!zK~!zK&Q!yr%!xi0!xZ~!xZ$66!xZ5!'5Y$!$Zd3T!$ZdF!xZ:!$ZO-!#4#~!#4#~!#4#p!$[G-9eeQ9feQ:Wf9O6Q:dQ6HfB!&br&:Y!#iZ$;JQ6JfB!&zq5:XO4Q6NO3S;K!&br';L!se+2DO2Q6RfBQ;K!sV%!&]32:XO2O2O6!$<8&Q!$[=%b!$;03:Y!$[=9:Y!$[=5!$~d,;M!$;G+;M!$;G$;N!#mtB!t:-Q!$[%'9nQ;NQ9oQ2|Q!$ZK'!#t4$rO2S;OQ!#m9'!#m/1!#mz$!$ZU&!#m6,;P!#m6+!s2+!$ZU-9r!%#Z2qQ1uQ!%tl79s!%tl-!#mR&!$ZA$!#?C~!#?C91~Q9tO1S;Q!#?K4;Q!#?K4;Q!#?K=;Q!#?KA!#Lk$!$40ww!sHD0!sHD!$P+,!#Qj89|O6!$XLX9AQ91Q9~Q:!#L+G!$50-D!$50%AfXf[!$Ws5!#62~!#62~!#62q!sj%!#C/'!$X`'!#<#~!#<#9:3!#<#4:3!#<#4:3!#<#=!$Y?,!#<#8!|[~!|[O!$Xh$!{v\!#F>%0O2!{uTWfZ!{u~!{u~!{u~!{u&!{\~!{\=5!{\65!{\65!{\?5!{\z67!#99~!#995:!#8xV69!|$-TQ:0!$[:0!|$G3!|$~!|$~!|$~!|$0!$\R,:7!&,^%;Of8!#H&1;JQ!#GK,!$\G&BQ;K!$\G834Q9h!$YE$;R!#Fk%;M!$<q$;S!#U#%;MO!$YS0;RO!$YS&;S!$YS-!#H&7;S!#H&62N!#H,&5Q:R!'Hb+:R!#Gn%TQ:ZO3!&Y089VO1S;!$@,'S;V!#HW,V!sg&W!#HW4!$\x,!tg1g02>oQ;T!+Zr%2w!#hF&!'NZ,!+vo,S;XQ:ZQ;Wg02@M!$]D$Ak!'I3+:W!#H4%!'N_7!+f#,O2O2S;YQ34Q:a!$/W,!#Hc&!$:P%ZO2!xA'm!xA/m!xA9;S!xA&Z!xA'V!xA&[!xA'V!xA3Z!xA,[!xA1!$;b3[Q;[!xA;[Q6j!$>,%!#MP3!ww/\!ww-\!vr&]!wwA!tE0g02CI!&CY%;XQ:UQ;]g02Dh!wS%FG!wS-d!wS,;Y!tk$!v|%S;^!#M8,^!vc/:UQ34Q3O!#n=-_!vZ&!s9+!v_0:U!v_,_!v_0!tI&:UQ;_O3Q1\!s4&1!&6$+!tb/`!xc'UO2S;aQ;_f0!#5l%b!#SN3[Q3H!y#'!#SK1:SQ:ZO4Q;KO3S;b!#SK&!yC5[!yC&c!yC'\!yC&d!yC'\!yC3c!ub,d!yCB\Q;d!#Sb7^!t=&:O!xy,:O!xy&e!xyA!s{0g02Gf!$gl+:]Q;eg02IE!xy%Jd!xy-]!xy,!'Xj$C!$H1$;f!#Rf/!sP0f0Q!sE-!wc&]!'Xj$:]!$:i$6dQ:]!w\+\!'St'!#X%4ZQ:UO4Q;bO3S;g!'St;;d!w\&hQ:P!#e/&O!wN3h!wN+:P!wN3!$i[1N!te$DQ:]O3S;i!$JT0!&>B-!$im1;i!$im$;j!$J`3;i!$Er$;k!$im$;l!sE32DO2S;m!$im$;n!sd4rO2S;o!$im$;p!sE3:SO2S;qQ:TO3S;r!t'4ZO2S;s!$MJ$;t!$J~$;iO2S;uO2S;vO2S;wO2S;xO2S;yO2!#YM-!uK%z!xT-fB!};,{!sQ%fAQ;{!xa%fAO2Q;zf?O6Q;j!#]M;]O4Q;gO3S;|!$kY0;lQ;y!#8m+!'=z17L!#^h&;k!#8,%|!$kl0;nQ;x!z[,!'=S47PQ:]f>O6Q;m!#^X%|!ta%!#^X3]!#^X'2]Q;pQ;w!t#&;OQ!'<?17V!#?M&;o!tg,r!tg/rQ;v!tg'Z!vn-!w~$!vo'}!ue,1!#;`/!#6_,~!sX-!sw'TQ;}!}&'T!}&%1o!s[-<0g02LC!,'i'!sA+3S<1O6!vt+q!v1+:SQ:Z!v14Z!v10tQ;u!tP'UQ;`Q;aQ;s!vt,ZQ:!'@[3:U!si+!ua0kfC!$Uy/C!'??':SQ;~!'=s$:U!'?O$;fO!'?D>!sp66EO3S<2Q:SQ<0!ss0f0!sr3Q:T!so5!sb$f!sa1!'?^&!se+7[fB!$X41!tG%!u<$!}W$<4!sg4!s]%!s?'!s4&!sX&!s4$!sp'Q7]fBO1Q!'@,$^Q:S!'?}&O6Q7b!'@B%Q<0Q!xC%!{N%!xJ%!&C{+O4Q:`!$ry':V!#37+7dfC!#4k$!&D/?!$Wk593!$Wc'Df1O!$W`,!$sv?!#6\/!$_Q+fE!%r#3Ff!&=K87mf!$Yv%!&Di?!u%74!u%+Gf4!u%1!&E#A!st75!st+Hf5!uuH7!uu<I!uu19LO!$v41!&EQ<!ti76!ti+Kf8!u]1!&Eg9!sl77!sl+Lf9!uUF;!uU<M!xL4N!xL4!&F?9!tg78!tg+Of<!uS0!&FU2!sd79!sd+Pf=!uKD?!uK<Q!uK4R!uK5!&G,2!t_7:!t_+Sf@!uC,!s\+A!s\8;!s\+TfA!u;BC!u;<U!u;4Vf!&GS=!$cT7fD!$cS0WfD!u:4E!sI1XfE!u#@G!u#29JO3Q!&&o2!t&'G!t&1[fHO2g02MJfKfIf[Q1PfZfEfA!$}f'!&IMB!+;s%!+QA$5hQ5iO4S<!$y|$!&I\0!+;w,!$+o'K!$`A$!$`Q'L!$`Q,Q:jfL!$+o&<6!$+oBL!sV'!$+o'L!$+o'l!$+o'Q<6Q:tfM!$+l-M!sN%!#sq~1T!+jB+<7f!#aH$ZQ1[Q<7f!'Qn$SQ1XQ<7fj!#aP5<7f0fBf4!&;A$;A!#^A%!x`$fv!#sf~!#sfv!$N$D!+[6'!#a}-!yk7!{I$!#k#=TQ1Pf4!#a|K<!#j~%;fifl!#a|0i35!&E`$2!{'$35!#au<!s@7!s:K!sh$!#a?L!&<1'2135i363z!+OX$3!u2%Ti373z!+RL$!$ne%Up!#jO41!#}@$R!s+$!%PQ'yf!&Iz%<!'uf$!&px&fOQ3Ug02NaQ1RO1S<9!#F+%!si+!sf$3TQ:jQ:LO1S<!$Gh-<;Q:HQ1u!$z<%<!#<b$!#~S&!sn$p!,LZ,qQ!sW$f0Q:I!sN3Q:K!t>/!#J#-Q:!%Zj+!~8/!~+i!uW'1tf;!uQ/!&Tj+2f;O3fV!#m&2!s`/?!s`/=!s`-?O3fd!$g?3!s`-C!s`/>!s`-CO3fi!$gV<!si-H!si/!tX-fHO!#vz;y!%IcG!~<@MQ1q!$V+&W!$Y>$<@!s-$Q5G!~U,!&QXE!yz+x!u3-0O3!~0%f0fNO!#i~$!#lt-!&EB$!#lH$Y!#ltG!%5M$!#lt~!#lt\!&Dj/p!~A-Q<:g02OBQ:K!{cvOQ1PQ<<O2!{E6!sB%=O2!{#6!sB%>O2!za?!sK%?O2!zCA!$V#5!$if$!+zM+v!$kK24wO3S<A!$nS%Q5!$jC+!s[+<AQ9^!sB'!$i\,!&PQB:!&PJ-!$hbD!$g}~!$g}85!$g}K!$aRQ!t=96!$`%CW!$a2JV!soH!$`rN!$_\D!$^n,!sj;F!#@]L]Q<@!#@]1!$_ZUE!s+$}!s+$!$^f675!$^T%5Q1Tf4!$^T09=!&/B$1=Q1qf2f3!$\j&!+0e,tQ1z!$^D$O!{d$r!sA&5!$\Q77!$\Q6Q1tf6!#75+!#BU?!#Ba7!s+$B!$[b7;C!%#q&;BO2Q;D!#~1%Nf4fIfOfAflfo!&/u5!#8A~!#8A~!#8AQ!&zy$uQ!,fJ,3UQ<9O6O?!#PJ=JQ;e!&VS<\!&QA0!#Y`'!%GD@K!#SG;!&R94K!#SG,!%G^>L!sz<^!#TC3_!#TC4!sx6M!sx<_!tt4M!sx%!sk5N!sk:1f`!&Tt5!&VJ@P!%<21<B!tb-b!u\4cf!&VJ8!s]-3fb!tT4Q!&VJAS!v5<e!tQ4ff!&VJAR!ss:5fd!ss4e!&VJ+efR!'bY&!&VJz!%Ip'v!}Q2!sx4i383R1!tS$38!t#7!tM4m!sLHn!sLHo!sLHp!sLH6Q!#iG%!%Jk=!xk;D!wv18J!z8,!#7l,!&V~$212:i391!$f~$!$rZ$yf0O1!w'$!&W29!sL$x!sLCi3:4H12'!t$$:i3;4H11!s4%;g02O!,s%5O3g02Ph!s?23srcp,1n!,rw%3HOKO6!#UG%P!s+$Ni3<3H!'hH$3<i3=3H!'gS$3=i3>3H1!vy$3>i3?2H!s?%?i3@4Hret!s4$@i3A3!s3'Ai3B4regs!s4$Bo").
Qed.

End ALL.

End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
