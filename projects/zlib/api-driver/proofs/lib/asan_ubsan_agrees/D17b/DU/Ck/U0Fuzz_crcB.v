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
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0Fuzz_crcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_U0Fuzz_crcB () := KReplay.lz_vm "#$|6C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!t~=Z00C=9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DU2Ck;U0Fuzz_crcB3FXG4CRCB3UB2!tI,4Init5Logic3and!td/!sA-2eq00C8!t`Z8PropExec4getrK!v8D!wM>1Z!wF/!tp-4True01C!t'@7Z_to_bvC56Stdlib6ZArith6BinInt1Z6shiftr!sF=moduloC;!wbe:!wb%Base4BTAB!tB<3add!v/@3!sD@1!y_}L01!y&\:FuzzCrcLib3bT2!ut<4land!zR:x00I!tN[6CatSim6msteps00C:!soZ5WorldMTgt_checksum_fuzzer_dsl!sQ%1M?loaded_segments!|Zfmkst!#3'~H!xJg6mlaneY!sq\7FuzzLib6lkeepsC<!ufvUKBBK!yx;1!wpe6regupd!~?=mul!sC=pow!|sj3!|s>xorK!#8b;1K!|tj!#9n29Datatypes4bool00!#>,H6bv_eqb!#8:@4BvWf!x'fv_slli!t:A;bv_unsigned!tAhaddi!zQ:q01!vd<6option00K!sHC2!tue9step!v;%;!}Lnode>W_crc32_z_x280!t,tF!t,1!z2:?!s<2>!zB$!sE+8is_ecall!tmtD!tm0!#DT=N00!zVA5!|7$C!y_76eq_ind!sB88!sB%_r!xG~x284!xG~!t,xD!t,~!v;38!v;~!t,xD!t,~!v;3c!v;~!t,xD!t,~!v;29!#6-~!t,xD!t,1!#:7c5v_ad!#<ve8step!sq$!wv~29!#5]~!t,xD!t,~!v;3!#5]~!t,xD!t,~!v;3!#5]~!t,xD!t,~!v;2a!#5]~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;2b!#3z~!t,xD!t,1!#bsdv_lwC9!smZ3cks8CkTables4btab!t`e7step_lw!xg~x2b!#4@g!#m$,7btab_bs!yf~x2b4K!#_u@2!z-~x2b4!#aD<list!#swf3rdn!#Xq@9bv_!#`G$!v'<3nat!#s|3!sE21!#_XC1!#o'7!#te$!#`><!v$%1I4!#f8%9micromega:ZM!s1';!#fM$!v@$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKi!#r53!ul-uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE!slF5!sIE2!u,D3Op2!yh>!v<%1!v{<8B!um&C!yL@CZ!sT$Checker_sound!~oB1!sxA=!sx0C!z$<4find!#60rrd_btab!{d@1!{FF5!weI3!sMI5!#q&;2le!sB>t!#5R[5FuzzZ>land_255_range!#sHf<!sy$1020_14!tmb7z!#oJ$!#xf\WalkTac@getr_!#v_$s_hit!#6HA!#t0=prod!#70>!sF$1!zur9!#>#%_v!vpb4sx32!#@s~2b!#M-~!t,xD!t,~!v;3!#M-~!t,xD!t,~!v;2c!#M-~!t,x!v;/c0!#=jD7!#6_fD!$93$24_low32!#7`%!w_~2c!#[N~!t,xD!t,~!v;3!#5F~!t,xD!t,~!v;3!#5F~!t,xD!t,~!v;2d!#5F~!t,xD!t,1!#w%fxor!#w%jxo!$,`~x2d!#5]~!t,xD!t,~!v;3!#5]~!t,xD!t,~!v;3!#5]~!t,xD!t,~!v;2e!#5]~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;2f!#3z~!t,xD!t,~!v;3!#3z~!t,xD!t,~!v;3!#3z~!t,x!v;08!$T?jadd!$T?~x2f!#4n~!t,x!w/0c!$]cj1!#iscA!#is/miss!#gka6z!#Nv`!sl%5zv_l!$bSg<btab!#^F$32!uRf!$IM^!#nw+sll!#nw]F!$h_$:!$h_$_upd!srd;!sr&refl!ss\<RefMemcpyLib?not_in_regs_dec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

(** registers the loop never writes: UKB ++ t0 a0 a2 *)
Definition UKBB : list reg := [2; 3; 4; 5; 10; 12]%bv.

Lemma UKBB_UKB : forall regs r, lkeeps UKBB regs r -> lkeeps UKB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCB.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation WD := (Wd BA).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof. intros. apply Wd_range. exact BA_rng. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn USEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof.
    intros a Ha Ha4. apply (rd4_bytes_at_v USEGS m a (WD a)); [lia | lia | |].
    - intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
      replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
    - unfold Wd, wle. rewrite !Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).

  Ltac lw_pl F D Hbs Hv :=
    chain_step;
    [ reflexivity
    | eapply step_lw; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hbs with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hbs
      | exact Hv ]
    | step_simpl; gres; rewrite zv_lw by apply WD_rng ].

  Ltac lw_btab F D k idx fv :=
    chain_step;
    [ reflexivity
    | eapply step_lw with (v := Z_to_bv 64 (btab k idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; rewrite ?land_1020_6, ?land_1020_14;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (BTAB + 1024 * k + 4 * idx) by (unfold BTAB; lia) end;
        apply rd_btab; [exact Himg | lia | first [apply land_255_range | apply shiftr24_low32_range] ]
      | apply btab_bs_v; [lia | first [apply land_255_range | apply shiftr24_low32_range] ] ]
    | step_simpl; gres; rewrite zv_lw by apply btab_range32; change (sx32 (btab k idx)) with fv ].

  Ltac srliR F D y Hy := stepi F D; znorm; rewrite (zv_srli y _) by exact Hy.

  (** loop-head register file *)
  Definition UBH (regs : bvmap 5 word) (x0 x1 x2 x3 x4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 x0 /\ getr regs 6 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
    /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0.

  Definition UB1 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 y0 /\ getr regs 6 = Z_to_bv 64 y1 /\ getr regs 17 = Z_to_bv 64 y2
    /\ getr regs 16 = Z_to_bv 64 y3 /\ getr regs 15 = Z_to_bv 64 y4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0
    /\ getr regs 22 = Z_to_bv 64 (BTAB + Z.land y0 255 * 2 ^ 2)
    /\ getr regs 23 = Z_to_bv 64 (BTAB + Z.land y1 255 * 2 ^ 2)
    /\ getr regs 24 = Z_to_bv 64 (BTAB + Z.land y2 255 * 2 ^ 2)
    /\ getr regs 25 = Z_to_bv 64 (BTAB + Z.land y3 255 * 2 ^ 2)
    /\ getr regs 26 = Z_to_bv 64 (BTAB + Z.land y4 255 * 2 ^ 2)
    /\ getr regs 27 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y0 6) 1020)
    /\ getr regs 1 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y1 6) 1020)
    /\ getr regs 13 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y2 6) 1020)
    /\ getr regs 29 = Z_to_bv 64 (Z.shiftr y3 6)
    /\ getr regs 30 = Z_to_bv 64 (Z.shiftr y4 6).

  Lemma ub1 : forall regs (x0 x1 x2 x3 x4 a cnt : Z),
    UBH regs x0 x1 x2 x3 x4 a -> getr regs 7 = Z_to_bv 64 cnt -> lrng (x0, x1, x2, x3, x4) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x1e8)) : word) m rom)
      /\ UB1 r (Z.lxor (sx32 (WD a)) x0) (Z.lxor (sx32 (WD (a + 4))) x1) (Z.lxor (sx32 (WD (a + 8))) x2)
             (Z.lxor (sx32 (WD (a + 12))) x3) (Z.lxor (sx32 (WD (a + 16))) x4) a
      /\ getr r 7 = Z_to_bv 64 (cnt - 1)
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a cnt (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28) R7 HL Ha Ha20.
    cbn [lrng] in HL. destruct HL as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (rd4 a ltac:(lia) ltac:(lia)) as (bs0 & Hbs0 & Hv0).
    destruct (rd4 (a + 4) ltac:(lia) ltac:(lia)) as (bs1 & Hbs1 & Hv1).
    destruct (rd4 (a + 8) ltac:(lia) ltac:(lia)) as (bs2 & Hbs2 & Hv2).
    destruct (rd4 (a + 12) ltac:(lia) ltac:(lia)) as (bs3 & Hbs3 & Hv3).
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0) as Hy0.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1) as Hy1.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2) as Hy2.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3) as Hy3.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4) as Hy4.
    set (y0 := Z.lxor (sx32 (WD a)) x0) in *.
    set (y1 := Z.lxor (sx32 (WD (a + 4))) x1) in *.
    set (y2 := Z.lxor (sx32 (WD (a + 8))) x2) in *.
    set (y3 := Z.lxor (sx32 (WD (a + 12))) x3) in *.
    set (y4 := Z.lxor (sx32 (WD (a + 16))) x4) in *.
    eexists. split.
    - notrap F_crc32_z_x134 D_crc32_z_x134.
      stepz F_crc32_z_x138 D_crc32_z_x138. notrap F_crc32_z_x13c D_crc32_z_x13c.
      stepz F_crc32_z_x140 D_crc32_z_x140. notrap F_crc32_z_x144 D_crc32_z_x144.
      notrap F_crc32_z_x148 D_crc32_z_x148. notrap F_crc32_z_x14c D_crc32_z_x14c. notrap F_crc32_z_x150 D_crc32_z_x150.
      lw_pl F_crc32_z_x154 D_crc32_z_x154 Hbs0 Hv0.
      lw_pl F_crc32_z_x158 D_crc32_z_x158 Hbs1 Hv1.
      lw_pl F_crc32_z_x15c D_crc32_z_x15c Hbs2 Hv2.
      lw_pl F_crc32_z_x160 D_crc32_z_x160 Hbs3 Hv3.
      lw_pl F_crc32_z_x164 D_crc32_z_x164 Hbs4 Hv4.
      stepz F_crc32_z_x168 D_crc32_z_x168.
      stepz F_crc32_z_x16c D_crc32_z_x16c. fold y0.
      stepz F_crc32_z_x170 D_crc32_z_x170. fold y1.
      stepz F_crc32_z_x174 D_crc32_z_x174. fold y2.
      stepz F_crc32_z_x178 D_crc32_z_x178. fold y3.
      stepz F_crc32_z_x17c D_crc32_z_x17c. fold y4.
      stepz F_crc32_z_x180 D_crc32_z_x180. stepz F_crc32_z_x184 D_crc32_z_x184. stepz F_crc32_z_x188 D_crc32_z_x188. stepz F_crc32_z_x18c D_crc32_z_x18c. stepz F_crc32_z_x190 D_crc32_z_x190.
      srliR F_crc32_z_x194 D_crc32_z_x194 y0 Hy0. srliR F_crc32_z_x198 D_crc32_z_x198 y1 Hy1. srliR F_crc32_z_x19c D_crc32_z_x19c y2 Hy2.
      srliR F_crc32_z_x1a0 D_crc32_z_x1a0 y3 Hy3. srliR F_crc32_z_x1a4 D_crc32_z_x1a4 y4 Hy4.
      stepz F_crc32_z_x1a8 D_crc32_z_x1a8. stepz F_crc32_z_x1ac D_crc32_z_x1ac. stepz F_crc32_z_x1b0 D_crc32_z_x1b0. stepz F_crc32_z_x1b4 D_crc32_z_x1b4. stepz F_crc32_z_x1b8 D_crc32_z_x1b8.
      stepz F_crc32_z_x1bc D_crc32_z_x1bc. stepz F_crc32_z_x1c0 D_crc32_z_x1c0. stepz F_crc32_z_x1c4 D_crc32_z_x1c4.
      stepz F_crc32_z_x1c8 D_crc32_z_x1c8. stepz F_crc32_z_x1cc D_crc32_z_x1cc. stepz F_crc32_z_x1d0 D_crc32_z_x1d0. stepz F_crc32_z_x1d4 D_crc32_z_x1d4. stepz F_crc32_z_x1d8 D_crc32_z_x1d8.
      stepz F_crc32_z_x1dc D_crc32_z_x1dc. stepz F_crc32_z_x1e0 D_crc32_z_x1e0. stepz F_crc32_z_x1e4 D_crc32_z_x1e4.
      apply mst_refl.
    - unfold UB1. post.
  Qed.

  Definition L01 (y : Z) : Z := Z.lxor (bT1 y) (bT0 y).

  Definition UB2 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 (Z.shiftr (y0 mod two32) 24) /\ getr regs 6 = Z_to_bv 64 (Z.shiftr (y1 mod two32) 24)
    /\ getr regs 17 = Z_to_bv 64 (Z.shiftr (y2 mod two32) 24) /\ getr regs 16 = Z_to_bv 64 (Z.shiftr (y3 mod two32) 24)
    /\ getr regs 15 = Z_to_bv 64 (Z.shiftr (y4 mod two32) 24) /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0
    /\ getr regs 22 = Z_to_bv 64 (L01 y0) /\ getr regs 23 = Z_to_bv 64 (L01 y1) /\ getr regs 13 = Z_to_bv 64 (L01 y2)
    /\ getr regs 29 = Z_to_bv 64 (L01 y3) /\ getr regs 30 = Z_to_bv 64 (L01 y4)
    /\ getr regs 27 = Z_to_bv 64 (bT2 y0) /\ getr regs 1 = Z_to_bv 64 (bT2 y1)
    /\ getr regs 24 = Z_to_bv 64 (Z.land (Z.shiftr y2 14) 1020)
    /\ getr regs 25 = Z_to_bv 64 (Z.land (Z.shiftr y3 14) 1020)
    /\ getr regs 26 = Z_to_bv 64 (Z.land (Z.shiftr y4 14) 1020).

  Lemma ub2 : forall regs (y0 y1 y2 y3 y4 a : Z),
    UB1 regs y0 y1 y2 y3 y4 a ->
    0 <= y0 < two64 -> 0 <= y1 < two64 -> 0 <= y2 < two64 -> 0 <= y3 < two64 -> 0 <= y4 < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x1e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x280)) : word) m rom)
      /\ UB2 r y0 y1 y2 y3 y4 a
      /\ getr r 7 = getr regs 7
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs y0 y1 y2 y3 y4 a HB Hy0 Hy1 Hy2 Hy3 Hy4.
    destruct HB as (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28
                    & R22 & R23 & R24 & R25 & R26 & R27 & R1 & R13 & R29 & R30).
    eexists. split.
    - lw_btab F_crc32_z_x1e8 D_crc32_z_x1e8 0 (Z.land y4 255) (bT0 y4).
      lw_btab F_crc32_z_x1ec D_crc32_z_x1ec 1 (Z.land (Z.shiftr y0 8) 255) (bT1 y0).
      lw_btab F_crc32_z_x1f0 D_crc32_z_x1f0 0 (Z.land y0 255) (bT0 y0).
      lw_btab F_crc32_z_x1f4 D_crc32_z_x1f4 0 (Z.land y1 255) (bT0 y1).
      lw_btab F_crc32_z_x1f8 D_crc32_z_x1f8 0 (Z.land y2 255) (bT0 y2).
      lw_btab F_crc32_z_x1fc D_crc32_z_x1fc 0 (Z.land y3 255) (bT0 y3).
      lw_btab F_crc32_z_x200 D_crc32_z_x200 1 (Z.land (Z.shiftr y1 8) 255) (bT1 y1).
      lw_btab F_crc32_z_x204 D_crc32_z_x204 1 (Z.land (Z.shiftr y2 8) 255) (bT1 y2).
      stepz F_crc32_z_x208 D_crc32_z_x208. change (Z.lxor (bT1 y0) (bT0 y0)) with (L01 y0).
      srliR F_crc32_z_x20c D_crc32_z_x20c y0 Hy0.
      stepz F_crc32_z_x210 D_crc32_z_x210. change (Z.lxor (bT1 y1) (bT0 y1)) with (L01 y1).
      srliR F_crc32_z_x214 D_crc32_z_x214 y1 Hy1.
      stepz F_crc32_z_x218 D_crc32_z_x218. change (Z.lxor (bT1 y2) (bT0 y2)) with (L01 y2).
      srliR F_crc32_z_x21c D_crc32_z_x21c y2 Hy2.
      stepz F_crc32_z_x220 D_crc32_z_x220. stepz F_crc32_z_x224 D_crc32_z_x224. stepz F_crc32_z_x228 D_crc32_z_x228. stepz F_crc32_z_x22c D_crc32_z_x22c.
      stepz F_crc32_z_x230 D_crc32_z_x230. stepz F_crc32_z_x234 D_crc32_z_x234. stepz F_crc32_z_x238 D_crc32_z_x238. stepz F_crc32_z_x23c D_crc32_z_x23c.
      lw_btab F_crc32_z_x240 D_crc32_z_x240 1 (Z.land (Z.shiftr y3 8) 255) (bT1 y3).
      lw_btab F_crc32_z_x244 D_crc32_z_x244 1 (Z.land (Z.shiftr y4 8) 255) (bT1 y4).
      lw_btab F_crc32_z_x248 D_crc32_z_x248 2 (Z.land (Z.shiftr y0 16) 255) (bT2 y0).
      lw_btab F_crc32_z_x24c D_crc32_z_x24c 2 (Z.land (Z.shiftr y1 16) 255) (bT2 y1).
      stepz F_crc32_z_x250 D_crc32_z_x250. change (Z.lxor (bT1 y3) (bT0 y3)) with (L01 y3).
      srliR F_crc32_z_x254 D_crc32_z_x254 y3 Hy3.
      stepz F_crc32_z_x258 D_crc32_z_x258. change (Z.lxor (bT1 y4) (bT0 y4)) with (L01 y4).
      srliR F_crc32_z_x25c D_crc32_z_x25c y4 Hy4.
      stepz F_crc32_z_x260 D_crc32_z_x260. stepz F_crc32_z_x264 D_crc32_z_x264. stepz F_crc32_z_x268 D_crc32_z_x268. stepz F_crc32_z_x26c D_crc32_z_x26c. stepz F_crc32_z_x270 D_crc32_z_x270.
      stepz F_crc32_z_x274 D_crc32_z_x274. stepz F_crc32_z_x278 D_crc32_z_x278. stepz F_crc32_z_x27c D_crc32_z_x27c.
      apply mst_refl.
    - unfold UB2. post.
  Qed.

  Lemma ub3 : forall regs (y0 y1 y2 y3 y4 a : Z),
    UB2 regs y0 y1 y2 y3 y4 a ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x280)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x300)) : word) m rom)
      /\ UBH r (mlaneY y0) (mlaneY y1) (mlaneY y2) (mlaneY y3) (mlaneY y4) (a + 20)
      /\ getr r 7 = getr regs 7
      /\ lkeeps UKBB regs r.
  Proof.
    ltac2:(KReplay.run1z (kr_t_U0Fuzz_crcB ()) [] "#2oWp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=g003LS1>Q!s%1g003jf6f5f4f3f2f1f0O7g005GS1?g005bS1@Q1<g006<S1Af7g007CS1BQ!ti$7fS1C!tW$1!s%$!t]&DO1S1EO1S1Fg008DS1GO3S1HO2g008`S1IQ1;g009FS1Jg009fS1Kf6Q!sr&!s%n:O1!s$%S1LO1S1M!s6'!s$GS1NO2!tc1!uZ,OO1S1PO1S1QO1S1RO2O2S1SO3Q1?Q!vS$Q1Af7Q!vI$!sk$!sX$TQ!v&%UO2Q!u}$Q1JQ1Kf5Q!t;%!sn&V!sn>1Q!xY%WO1S1X!sv&Y!sv24!sv/!ss>9O1S1Z!sk&[!sk23!skJ1Q!xa%\O1S1]!ss&^!ss22!ssM!{a$_O1S1`!ss&a!ss'f1!sc@!wi%!{u$bO1O1!se&c!se'g00:FS1dO2S1e!tSA!sf/f!sf-;ZS1gQ1d!sN$!yk$h!wz%i!tfA2!uN&j!yV%k!t%&l!vE,!s|+MO1S1mO2S1nO2S1o!twAjO1S1pO1S1q!sz&r!sz6!|,8Q!{Y5sO2S1tO2S1u!tEA!x[$v!vA+w!vA-<7S1x!sK$!{Z$yO1O2S1z!sv>8!sn+{!u2,xQ1W!sa%|!sa>b!sa+}!sa0p!sa%~!w\AEO1S20!si'21!u</US22O2S23!siA_!vW$24!si&5!si-=3S26f6!tX$27!vnA!sm&8!sm&9!uC+26f5!sh%:!sh>yO1S2;!sc&<!sc/4O1!}#CE!tJ%=!se&>!se/3O!}%D\!se%?!se&@!se/2!tLEy!se%A!se&B!v_->PS2C!v_%!sj>3!x-+D!tI,C!vT%!s];R!sX&E!t<-?XS2FQ1Jf4Q1FO!#8I-1!s%'v!|6&2G!s/'H!#4~DP!sP%I!tA&J!ts,!t<$3!t<%!sp,!w,:!vF&K!sm&L!sm22!sm1!s+$!s$Jg00@6S2MQ1=!s%$?g00@PS2Ng00AYS2Og00CHS2Pp,2fxf9!tf$;!v>1!#3^-1!s8020!u/%!#3t%S2RO1S2SO1S2TO1S2UO!#4-+2V!uT&Wp,1mp,3romO5Q!tH'0!tHC!s;'2!#511S2X!s1,Y!t2&Z!t2/S2[!x4$g00DOS2\f0g00ElS2]f8O1Q2]f7!s,%6!s,%5!s,%4O1Q1gf3Q1kO2O7!xu00!x--D!zb+^O2S2_Q1Af9Q2^O2O3g00G7S2`g00H?S2af9f0!x/'i201rpB0120O2f0!t',9Q1H!#5G+JQ1Kf8!#?'/2b!zT2:Q1UO2Q!s>7!#>}27!sp1c!sX5[O2Q!#@}3:Q!#>5$V!s>5!#=X+4!|=4:Q!#=8$e!s>5fO2Q!#<H3:Q!#;}$o!s>5rO2Q!#:X3:Q!#:=$z!s>5{O2Q!#9U3:Q!#9B$!#922:Q21O2Q!#8_3:Q!#8D+Q26f9!#7U$d!sM5!#7|/8!sM%!ul5!#7f07!sM%f!sM5>O2Q!#9M3:Q2@O2Q!#8{3:Q!#6X+Q2C!ts'g!sM5!#6C/8!#6C5:Q!#65+!#4'%7!#4'-S2h!sX5!#5L26!sX1!xR$!sU-!#5425!#54\!tX0;Q!#HJ39!{S1j!u22;!|,%!|E4;!{k%!|'4;!{k&S!s>5!{k,5!vs4;!{k:;!{k:;!{k:;!{k:;!{k:;!{k:;!{k:;!{k:;!{k2:!yv%k!sM59O2Q!|'4;!{\%!{t4;!{M&f!s>5@!{e7;!{M2:!z~6;!{J%!{b4;!{>58!#=22!sU1JO2Q!{S%!s;-LO2Q2i!zbOQ!#<i,Q2NQ2O!#;8'=Q!#;Q2!#:E$Q2\f0Q2]f<!#9~$;!s,%:!s,%9!s,%8!#:;$7!#:;3!#9v$=!#9v%Q2`Q2af=!#9l+!#9g6=!|H5;!|H1l!v?2>!|H&!s>6!#Py2:!sp1m!sX5^O2Q!}R4>!|b/8!wh4>!|b:>!|b:>!|b:>!|b:>!|b:>!|b:>!|b:>!|b:>!|b2=!|b%n!sM5!#9O/<!sM%!u<5!#9O0;!sM%p!sM5!}$$k!s>5@!}p7>!}$2!ts&q!sM5!#9O/<!}O6>!}75;!#8u0r!sX5!#9O2:!sX1sO3!sU0!#9O29!#9OZ!tV0?!#Az4<!#X?=?!#92%l!s>5!{N$m!s>5!{N,9!su7!{N8?!{N:?!{N:?!{N:?!{N:?!{N:?!{N:?!{N:?!{N2>!yY%t!sM59O2Q!{f4?!#92%!uE5!{0%p!s>5@!{H7?!{02>!za6?!#92%q!s>5!zy3<!#92=?!#92%!{6$!s;-LO2Q2s!zEM!#90=A!#90B@!#8s$?!s,%>!s,%=!s,%<!#90$;!#909A!#900A!#90@A!|'5>!#8>0!z/3B!|-&!s>6!#b62=!|u>B!|E/<!sE7!|E8B!|E:B!|E:B!|E:B!|E:B!|E:B!|E:B!|E:B!|E2A!|E%v!sM5!#8m/@!sM%w!sM5!#8m/?!sM%x!sM5!|c$t!s>5@!}S7B!|c2!ts&y!sM5!#8m/@!}26B!|r5?!#8;0!w05!#8m3>!sX1{O3!sU0!#8m2=!#8mX!tT0C!#@~4?!zt>C!#8S%u!s>5!{4,=!s]7!{48C!{4:C!{4:C!{4:C!{4:C!{4:C!{4:C!{4:C!{42B!y?%!s}5!#8S$v!s>5<O2Q!{=4C!zn&x!s>5@!{-7C!zn2B!zG6C!#8S%y!s>5!z_3@!#8S=C!#8S%!vp$!s;-LO2Q2{!z'K!#8Q=E!#8QBD!#8<$C!s,%B!s,%A!s,%@!#8Q$?!#8Q9E!#8Q0E!#8Q@E!{i5A!#8Q0}!v;2F!{l&!s>6!{l,@!vr4F!{l:F!{l:F!{l:F!{l:F!{l:F!{l:F!{l:F!{l:F!{l2E!{l%!se6!#7z/D!sM$30!sM5!#7z/C!sM%1!sM5!|2$!u35!|2%v!s>5!|20!ts%3!wR5!#7z0D!|Y6F!|A5C!#7H/3!v@6!#7z2B!sX14O3!sU0!#7z2A!#7zV!tR0G!#?n4B!#7x=G!zr/A!sE7!zr8G!zr:G!zr:G!zr:G!zr:G!zr:G!zr:G!zr:G!zr2F!x}%5!sM59O2Q2!s}6<O2Q!z{4G!zT%!zl4G!zT&!u,5!zT1F!z,6G!zQ%3!s>6!zE3D!#7`=G!zB%!zZ%!s;-LO2Q34!yiI!#7^=I!#7^BH!#7I$G!s,%F!s,%E!s,%D!#7^$C!#7^9I!#7^0I!#7^@I!{O5D!{O>J!{O/D!sE7!{O8J!{O:J!{O:J!{O:J!{O:J!{O:J!{O:J!{O:J!{O2I!{O%6!sM5!#7C/H!sM%7!sM5!#7C/G!sM%8!sM5!{m$5!s>5@!|]7J!{m2!ts&9!sM5!#7C/H!|<6J!{|5G!#6i0:!sX5!#7C2F!sX1;O3!sU0!#7C2E!#7CT!tP0K!zA/E!uI4K!zA:K!zA:K!zA:K!zA:K!zA:K!zA:K!zA:K!zA:K!zA2J!xL%<!sM59O2Q!zY4K!#6j%7!s>5!y{$8!s>5@!z;7K!y{2J!yT6K!#6j%9!s>5!yl3H!#6j=K!#6j%!z%$!s;-LO2Q3;!y8G!#6h=M!#6hBL!#6S$K!s,%J!s,%I!s,%H!#6h$G!#6h9M!#6h0M!#6h@M!zv/G!u|4N!zv:N!zv:N!zv:N!zv:N!zv:N!zv:N!zv:N!zv:N!zv2M!zv%=!sM5!#69/L!sM%>!sM5!#69/K!sM%?!sM5!{<$<!s>5@!|+7N!{<2!ts&@!sM5!#69/L!{c6N!{K5K!#5_0A!sX5!#692J!sX1BO3!sU0!#692I!#69R!tN0O!yx:O!yx:O!yx:O!yx:O!yx:O!yx:O!yx:O!yx:O!yx2N!x'%C!sM59O2Q!z84O!#5p%>!s>5!yZ$?!s>5@!yr7O!yZ2N!y36O!#5p%@!s>5!yK3L!#5p=O!#5p%!y`$!s;-LO2Q3B!xoE!#5n=Q!#5nBP!#5Y$O!s,%N!s,%M!s,%L!#5n$K!#5n9Q!#5n0Q!#5n@Q!zU:R!zU:R!zU:R!zU:R!zU:R!zU:R!zU:R!zU:R!zU2Q!zU%D!sM5!#5O/P!sM%E!sM5!#5O/O!sM%F!sM5!zs$C!s>5@!{c7R!zs2!ts&G!sM5!#5O/P!{B6R!{&5O!#4u0H!sX5!#5O2N!sX1IO3!sU0!#5O2M!#5OP!tL0S!y^:S!y^:S!y^:S!y^:S!y^:S!y^:S!y^:S!y^2R!wi%J!sM59O2Q!yv4S!#55%E!s>5!y@$F!s>5@!yX7S!y@2R!xq6S!#55%G!s>5!y13P!#55=S!#55%H!xl/S!#55%I!xUC!#53=U!#53BT!#4v$S!s,%R!s,%Q!s,%P!#53$O!#539U!#530U!#53@U!z;:V!z;:V!z;:V!z;:V!z;:V!z;:V!z;:V!z;2U!z;%K!sM5!#4s/T!sM%L!sM5!#4s/S!sM%M!sM5!zY$J!s>5@!{I7V!zY2!ts&N!sM5!#4s/T!{$6V!zh5S!#4A0O!sX5!#4s2R!sX1PO3!sU0!#4s2Q!#4sN!tJ0W!yD:W!yD:W!yD:W!yD:W!yD:W!yD:W!yD2V!wO%Q!sM59O2Q!y\4W!#4Y%L!s>5!x~$M!s>5@!y>7W!x~2V!xW6W!#4Y%N!s>5!xo3T!#4Y=W!#4Y%O!xR/W!#4Y%P!x;A!#4W=Y!#4WBX!#4B$W!s,%V!s,%U!s,%T!#4W$S!#4W9Y!#4W0Y!#4W@Y!yy:Z!yy:Z!yy:Z!yy:Z!yy:Z!yy:Z!yy2Y!yy%R!sM5!#4?/X!sM%S!sM5!#4?/!$am$3T!sM5!z?$Q!s>5@!{/7Z!z?2!ts&U!sM5!#4?/X!zf6Z!zN5W!#3e0V!sX5!#4?2V!sX1W!zk/Z!#4?4U!#4?L!tH0[!y&:[!y&:[!y&:[!y&:[!y&:[!y&2Z!w5%X!sM59O2Q!yB4[!#3}%S!s>5!xd$T!s>5@!x|7[!xd2Z!x=6[!#3}%U!s>5!xU3X!#3}=[!#3}%V!x8/[!#3}%W!wy?!#3{=]!#3{B\!#3f$[!s,%Z!s,%Y!s,%X!#3{$W!#3{9]!#3{0]!#3{@]!y_:^!y_:^!y_:^!y_:^!y_:^!y_2]!y_%Y!sM5!#3c/\!sM%Z!sM5!#3c/[!sM%[!sM5!y}$X!s>5@!zm7^!y}2!ts&\!sM5!#3c/\!zL6^!z45[!#310]!sX5!#3c2Z!sX1^!zQ/^!#3c4Y!#3cJ!tF0_!xh:_!xh:_!xh:_!xh:_!xh2^!vs%_!sM59O2Q!y$4_!#3I%Z!s>5!xJ$[!s>5@!xb7_!xJ2^!w{6_!#3I%\!s>5!x;3\!#3I=_!#3I%]!wv/_!#3I%^!w_=!#3G=a!#3GB`!#32$_!s,%^!s,%]!s,%\!#3G$[!#3G9a!#3G0a!#3G@a!yE:b!yE:b!yE:b!yE:b!yE2a!yE%`!sM5!#3//`!sM%a!sM5!#3//_!sM%b!sM5!yc$_!s>5@!zS7b!yc2!ts&c!sM5!#3//`!z26b!yr5_!~U1d!sX5!#3/2^!sX1e!z7/b!#3/4]!#3/H!tD0c!xN:c!xN:c!xN:c!xN2b!vY%f!sM5!~m$`!s>5!~m$a!s>5!x0$b!s>5@!xH7c!x02b!wa6c!~m&c!s>5!wy3`!~m>c!~m&d!w\/c!~m&e!wE;!~k>e!~kCd!~V%c!s,%b!s,%a!s,%`!~k%_!~k:e!~k1e!~kAe!y':f!y':f!y':f!y'2e!y'%g!sM5!~S0d!sM%h!sM5!~S0c!sM%i!sM5!yI$f!s>5@!z97f!yI2!ts&j!sM5!~S0d!yp6f!yX5c!}y1k!sX5!~S3b!sX1l!yu/f!~S5a!~SG!tB0g!x4:g!x4:g!x42f!v?%m!sM5!~9$g!s>5!~9$h!s>5!wn$i!s>5@!x-7g!wn2f!wG6g!~9&j!s>5!w_3d!~9>g!~9&k!wB/g!~9&l!w'9!~7>i!~7Ch!}z%g!s,%f!s,%e!s,%d!~7%c!~7:i!~71i!~7Ai!xi:j!xi:j!xi2i!xi%n!sM5!}w0h!sM%o!sM5!}w0g!sM%p!sM5!y/$m!s>5@!yw7j!y/2!ts&q!sM5!}w0h!yV6j!y>5g!}E1r!sX5!}w3f!sX1!$j4/j!}w5e!}wE!t@0k!wr:k!wr2j!u}%t!sM5!}]$n!s>5!}]$o!s>5!wT$p!s>5@!wl7k!wT2j!w,6k!}]&q!s>5!wE3h!}]>k!}]&!$fX/k!}]&!$fX7!}[>m!}[Cl!}F%k!s,%j!s,%i!s,%h!}[%g!}[:m!}[1m!}[Am!xO:n!xO2m!xO%u!sM5!}C0l!sM%v!sM5!}C0k!sM%w!sM5!xm$t!s>5@!y]7n!xm2!ts&x!sM5!}C0l!y<6n!x|5k!|i1y!sX5!}C3j!sX1!$[F/n!}C5i!}CC!t>0o!wX2n!uc%{!te2o!}%&u!s>5!}%$v!s>5!w:$w!s>5@!wR7o!w:2n!vk6o!}%&x!s>5!w'3l!}%>o!}%&y!vf/o!}%&z!vO5!}#>q!}#Cp!|j%o!s,%n!s,%m!s,%l!}#%k!}#:q!}#1q!}#Aq!x52!%KV$3!#F|2r!x5&!s>6!|X0o!se%}!sM5!xD${!s>5@!y47r!xD2q!s}%~!sM5!|X0p!xk6r!xS5o!{~040!sX5!|X3n!sX11!xp/r!|X5m!|XA!t<0s!#4a1!ua%4!u=3s!|>&|!s>5!vx$}!s>5@!w87s!vx2r!vQ6s!|>&~!s>5!vi3p!|>>s!vf%!v~%!s;-LO2Q41!v53!|<>u!|<Ct!|#%s!s,%r!s,%q!s,%p!|<%o!|<:u!|<1u!|<Au!ws2s!ws%!#:L2v!ws%!s>7>!se/!wC$S44!sM5@O2Q!xr4v!x&2u!se%5!sM5!{|0t!xQ6v!x95s!{J16!sX5!{|3r!sX17!xV/v!{|5q!{|?!t:0w!#3\1!u87w!vj%!w&4w!v[&4!s>5!v[0v!sz9DO2Q!vp4w!vL5t!{_>w!{_&6!v//w!{_&7!up1!{]>y!{]Cx!{H%w!s,%v!s,%u!s,%t!{]%s!{]:y!{]1y!{]Ay!wV2!vZ$S4!$Tt2z!wY&!s>6@!se/u!wA6z!we2!%_t$49!sM5!{B0x!sq9!wt3w!zh1:!sX5!{B3v!sX1!$\=/z!{B5u!{B=!t80{!~`2w!u66{!{$&8!s>5!vA0z!sb9!{$$9!s>5!v23x!{$>{!{$&!$X[/{!{$&!$X[/!z~>}!z~C|!zi%{!s,%z!s,%y!s,%x!z~%w!z~:}!z~1}!z~A}!w<2!ys&!$Mj2~!w?&!s>6!w?0}!se%=!sM5!zZ0|!wf6~!wN5{!z$1>!sX5!zZ3z!sX1?!wk/~!zZ5y!zZ;!t6/p+01@!}^2!yw6!sM&!v,0~!sM<!zI$=!sA8!u|3|!zL=!sX&!zO$>!ub-!s>&!zR$?!uN,!zP=p+01B!zSBp+01!%$$$!t,$!zK%~!s,%}!s,%|!zY%{!zY9!t3&!z\-!s8$!z_@!sZ&!wC0|!vt9!%+f1!s`$!zM%@!sS8D!sS2A!s}<!wX2!v|%!z#0A!s^8!z\3~!s[1B!wx2C!z_5}!z_9!t:3D!uq5C!uD9D!z9&@!sA8!u_6A!z<AD!z<&A!uB2D!z<&!$XS'!z:AF!z:FE!z:+D!s0+C!s0+B!s0+A!zC$!wk&!zF;F!zF4F!zFDF!w+5!%&V$4C!v75!${-%!sA:!w/6!${4/S4D!s^8J!s^5!%'304E!wO2G!yk4!vL$!yn7!t>3H!|25F!yl9H!uH8E!yQAH!yQ&D!u$2H!yQ&E!tf%!yOAJ!yOFI!y1+H!s0+G!s0+F!s0+E!yO+D!yO=J!yO4J!yODJ!vg5H!vg9K!vg8!$qS/S4F!s^8!y16!$xy04G!w/2K!y18F!y15!t<3L!tt8I!x]AL!x]&F!tT2L!x]&GO3!x[CN!x[FM!x=+L!s0+K!s0+J!s0+I!x[+H!x[=N!x[4N!x[DN!v;8!$n904H!v>5!$gr%4H!v>2O!wl8J!wl3!su3P!y$8!$iC3!sX1L!tO'!wM@R!wMFQ!w/+P!s0+O!s0+N!s0+M!wM+L!wM=R!wM4R!wMDR!uv8!$c]04I!uy2!$]r%4IO3g00IX!u{>U!u{FT!u]+S!s0+R!s0+!vA1!u{%!$]k$S4J!u~8!$]q$S4K!v%/!$]w3g00J2S4LQ!s%~L!uU$Q1H!w#%g00K;S4M!%3g$!vh%!%3j'g00KX!%~/&!&<'$4NQ4NO2S4OO2S4PO2S4QO3S4RQ1U!wy&!ss/R!ss,Q!sY%SO2S4TO3S4UQ1Y!sY6Q!sY4VO2S4WO3S4XQ1[!sY6P!sY4YO2S4ZO3S4[Q1^!sY6O!sY4\O2S4]O3S4^Q2E!sY&1gQ1n!zC,!$\V02S4_O3S4`Q2J!sV9P!sV3aO3S4bQ2L!sV9O!sV3cO3S4d!wt+!sV$tQ4P!sD%eO3S4f!w@,!sD&S!sD%gO3S4h!w',!sD&V!sD%iO3S4j!vn,!sD&Y!sD%kO3S4l!vY,!sD&\!sD%mO3S4n!vD,!#;_$!$o_$4oO3S4p!v1,!sC%!$qJ$4qO3S4r!uv,!sC%!$q@$4sO3S4t!zY/L5S4u!zS$!sH%vO3S4w!z%-!sC$!$l=$4xO3S4y!yk-u!td-zO3S4{!yU-u!td-|O3S4}!y?-u!td-~O3S50!td/M=S51Q!tg+!u;&!tq$O2S52O3S53!ts,!sR+R!sR+R!sR'4O3S55!u&,!sR+Q!sR+Q!sR'6O3S57!u9,!sR+P!sR+P!sR'8O3S59!uH,!sR+O!sR+O!sR':O3S5;!yz,!#5N'O2S5<O3S5=!uC,!#5a'O2S5>O3S5?!u4,!#5t'O2S5@O3S5A!t},!#6/'O2S5BO3S5C!tn,!#9]'O2S5DO3S5EQ1a!sC&!#6_$N!#6_$5FO2S5GO3S5Hg00M[S5I!#824T!#821S5J!sE'Q5HQ!&3E15!$\l%2\!sC$!#8FI!u&+Q5F!#8C-1A!sl$^O2S5L!#8N%T!s6&MO3S5N!#8Q+TQ5HO3S5OO2S5PO2S5Qg00N6S5RQ2OQ!u+,g00O?S5SQ1=g00O_S5TQ15!&4S&FQ1Gg00PLS5U!s7%O2dO3S5V!sH&22Q1GQ!sC%22!sC&WO3S5X!tU%!#8f&5Vg00PoS5Y!u0+5VO2g00R8S5ZQ10!&DH$5[Q1BQ5[Q4N!t$&!s2$!t$&\O2S5]O2O3n010!s#$20001g00RbS5^!&8Y%2V!td';Q2V!sb&_Q1C!&I~$5`O2S5a!#=B/5Kg00SkS5bg00TES5cQ1<O1S5dg00Tg!s3$O2S5eg00UIS5f!xb%2O!uB&_!st,g00VUS5gQ5V!s%$\g00X4Q5bQ5Sg00YSS5hQ5gO1!uu$ZSO=g00\2S5iQ16f0O1Q16f1O1!xh'6f2O1f1f!#ry&>Q5Zf3f2O2!s/%1O!~x$jpB1000!sI,2f1!sI%2f0!#Ca'6f3O1!sA$3!sV%S5kQ5j!sB&4O1!t$$!sB&g00\P!&UZ%3f0n20!w<'12!s-%0i212b!#?M$1i222b1!s2$2i231n!s1$3S5lQ!uR45kpB1121!s+$2!s+$3S5mf0!}O$!&=g1!&=U$UO1S5n!&=I'5o!&<'$5pQ5^Q2WQ!xE%qQ5b!uw$oO2!v&+Q1;Q5p!v+$!s1$qO2O3dO4i241HpB2124!|s'!tI$!t&$!yW&5o!yW&rQ5aO3g00]4S5sQ1<Q5pQ1<!#3'0!{W&VQ1HQ!{R+V!&=-$5ZQ!{E1O3O2S5tO2O3f0!#Di0!st+!s%~!ty-!#:>%!#@W,U!#@W25uO2S5vO3S5w!#Bs8T!sY,S5x!s\&yO2S5zO3S5{Q1YQ4QO3Q1[Q4TO3Q1^Q4WO3!#AM;S!#@E15|O3!#AJ;R!sS3}O3Q2LQ4_O3!#@w25u!sI%~O3!#@t25y!sA$6!||$YQ4e!t~&g!t~&i!t~/!#=8,S61!tk/!#<~,S62!tX&o!tX/!#;~$!${W$63!tW/!s@%!$}?$64!tV&v!tV&x!tV&z!sr/!#<u'U!#<u'U!#<u%65O!#>r6T!sO+T!sO'6!t8%52!t8%5!tH$^Q56!t8/!#:;$!u+&7!t%/!#LO'O2S68!sr&<!sr&>!sr&@O3!#<n2P!#OL$!vB$!#<,069O3i251bpB0125g00]PS6:!}]$!uD%xO2S6;!};Bf0!#Jy$6<O3Q5p!|v069O3!t+%Q!t#%5z!st?f0!si@!#<K$!s]1U!tS$zO3S6=!sa3!#>x'SQ1=Q!#<h/T!#<F+1T!#4/$6>Q5WO3S6?Q6=Q4LQ6=Q6>!#3l$!s2%O2Q!#;d3101Q5^Q5r!#5v$6@!#3n~!#3n86=Q1U!~X&Y!~X&[!~X%1^Q4Z!|`%!}f%J!}f%2LQ4a!z6%!}@%U!}@&Y!}@&[!}@%1^Q4k!sf%!|t%J!|t%2LQ4q!sf&4!sf&v!sf&x!sf&z!sf&|!sN&!{N$U!{f&Y!{f&[!{f&^Q58!sN&8!sN&<!sN&>!sN&@!sN&BO!{J-4JO2S6A!{C4Q5eQ!#?'+Q6=Q5r!#?%/]nS6BQ6>!xQ$\g00_M!#?%$Q5hQ6B!#>|%`lO=Q5lQ!#<$:1Q!#;x,6C!#;x$6D!y$$p!y$&E!#;x%6C!#;x16D!#;x'6E!#;x%!#;s5!s}$!#;s%6C!zj&FQ6@O3Q!#;n$6D!|c7!|/&W!#9v8V!#9v26GO2S6HO3S6I!wF$!{^%I!&?i$!#<4~!#<4@!t\&vO3S6J!y#$!~K$K!yz$Q!yz&T!#;+=!%-C02S6L!{/%!#;4$L!|#%!#:_16G!sQ%M!zJ&~!zJ%!|:%[!|:&^!|:%!#:L1!#7H%N!t3%!#:T$L!|L%!#::1!%2B$6O!t2%!#:B$Y!|^&[!|^&^!|^&!#:$3V!#9W'V!#9W&P!so&5!so&!|g$[!}#&^!}#&!#9_0!tQ&Q!s`&7!s`&8!s`&<!s`&!}9$!#9M0Q!#9M<R!#8B1!#C''UO2S6S!zj8!z2'f0!z%$S6TO3Q6D!#8X0!t#3!#:98!sr&6<!shF!#:,8!sh%f0!sg@!#:'05{!sQ3!#9s=X!#9s,X!~/&U!#9s%VQ5{Q4L!sw$!};'!s2$!#9s=6F!#3q%!#dN069!#5\15{Q6F!#5\/bKS6XQ6U!t:$\g00cj!#5\,X!#5\%eI!#5\@!#Ja'TO1S6YO1S6Z!#5l+[!#5l%\!ty$D!ty&]!#5l&[!#5l2\!#5l+]!#5l=[!#5l,[!vc&^Q6W!#5l+\!#5l9!#5o%X!#5o8W!#5o3_O2S6`!|1&HO3S6aQ1Y!#5w&a!&<X$!#5w~!#5w=!tY&vO3S6b!}j$zO3S6cQ1^!#5t$!#5l:U!#5l2d!#4_%L!#5l%|O!#5l4_!sQ%e!v&&M!#35$!#5t$[!#5t%^!#5t$!#5l1!#FP%f!t3&N!#5l%1O!#5l3!%9?$6g!t2&O!#4A%3!t2&!#G\%!#5t$!#5l3W!#5l'W!#5l&h!so&P!so&5!so&!#?]&!#7?/!#5l$!tQ&i!s`&!#B7%!#5t$[!#5t%^!#5t%!#5l0R!#5l<j!#5l7W!yT$S6k!#468!xL$!#5b$\!~:1j!#5bI!sh%<!shF!#5b:aQ1Y!#5b$!sg<!#5b06K!sQ3!#5b=Z!#5b,Z!}}&l!#5b%mQ6K!tQ$KQ6l!|~'KQ6l!#5b>^!#3g%n!#7_1!#D@2KQ6^!#5b/fhS6oQ6l!t:$\g00hG!#5b,o!#5b%if!#D@B!#5R-p!#5R%q!ti$\!ti&r!#5R&p!#5R2q!#5R+r!#5R=p!#5R,p!vS&sQ6n!#5R+q!#5R<!#5U%Y!#5U8X!#5U3tO2S6u!{r&`!{r&HO3S6vQ1[!w]'v!&9d$!#5]~!#5]:!tV&vO3S6w!}P$zO3S6x!#5R;V!#5R2y!#4E%d!#4E%LO!#5R4t!sQ%z!v#&!#MD%!#5Z$[!#5Z%^!#5Z$!#5R1!#BC%{!t3&f!t3&NO!#5R3!%H:$6|!t2&g!t2&O!#4#%3!t2&!#CO/!#5R'X!#5R'X!#5R&}!so&h!so&P!so&5!so&!#Vy5!tQ&!#ZX%!#5Z$Y!#5Z%[!#5Z%^!#5Z%!#5R0S!#5R;70!#5R7X!yI$S71!#3~8!xD$!#5R$q!ye0!su4!#5R:!sh%<!shF!#5R:vQ1[!#5R$!sg<!#5R1c!sQ3!#5R=]!#5R,]!}}%72!#5R$73Q6c!tQ$cQ72!|s'cQ72!#5R>s!#3g$74!#7O1!#5R2cQ6s!#5R/kES75Q72!t:$\g00ld!#5R+75!#5R%nC!#D6C1Q6YO1S76!#5Z'77!#5Z$78!tq$q!tq&9!#5Z%77!#5Z178!#5Z'79!#5Z<!s}$!#5Z%77!v[&:Q74!#5Z'78!#5Z?!#5]%Z!#5]8Y!#5]27;O2S7<!{}&u!{}&`!{}&HO3S7=Q1^!wp&!s2$!#5e~!#5e:!tS&vO3S7>!#5W;!%Rf,S7?O2O2S7@O3S7AQ2JQ!#5e$L!#5e$!#5]17;!sT%B!v#&z!v#&!#fE%!#5e$^!#5e$!#5]1!#B4$7C!#5]%{!t3&fO!#5]3!%UK$7D!t2&|!t2&!#]/%!#5e$^!#5e%!#5]3Y!#5]'Y!#5]%7E!so&}!so&h!so&P!so&5O!#5]3!tQ&F!s`&!#UV&i!s`&!#Vv%!#5e$!#5]0T!#5]<G!#5]7Y!yA$S7H!zm8!x?%6TO3Q78!#420G!#5]H!sh&<!shF!#5]9!sh$f0!sg@!#5]1x!sQ3!#5]=R!#5],R!~$&IQ5WO3Q6!#7,$xQ7Ig00obS7JQ1AQ6x!sb'k!sb-k!sb&KO2!sK&7I!wP%!#6%47:!#46%L!#7~1Q5eg010jS7M!#6-+xQ7:!#6--125S7NQ7IQ7K!ti$13T!#6-,N!#6-$153!#DZB!#5~-O!#5~%P!tn$8!tn&Q!#5~&O!#5~2P!#5~+Q!#5~=O!#5~,O!v@&RQ7L!#5~+P!#5~B!#6%%[!#6%8Z!#6%3SO2S7T!|I%!#61$Y!#61%[!#61%^!#61%UQ2EQ!xB%7U!%d^%!s1$2EO2S7V!#6<~!#6<2!t[%!#6-7!%\?02S7WO3S7XQ2JQ!#66$YQ2L!#66$!#6-2!$7;$7Z!v+&B!v+&z!v+&!#b#%6M!#6-4!#Bh$7[!#6-$!#66$L!#66$!#6-1!%`D$7\!t2&D!t2&|!t2&!#vY%!#66$!#6-3Z!#6-'Z!#6-&]!so&E!so&}!so&h!so&PO!#6-3!tQ&^!s`&F!s`&!#Up&!#mb%!#66$!#6-0U!#6-<_!#6-7Z!y>$S7`!#4Z8!yi&f0Q!yU%Q7P!~A1!s|;!z1%a!s|@!sS&[!tQ&b!$+$%!t1Do!tzC!s~'2E!v&&!syD!va$7?O2S7c!u&Bof0O2S7d!s}F7@!sr=!#8P$!sg<!#8P07A!sQ3!#8P<2I!$4T,I!#4R%e!#8P$7A!tN$AQ7e!#3/&AQ!#81&!s=$!#81;R!#6A%f!#:R1Q5eQ!#8+,7AQ7R!#8+/6RS7g!t?$KQ7eg0181!#8+,!$2x%19P!#dDF!#dG$SO1S7hO1S7iO1S7j!#8D+!'VS%7l!u%$P!u%&m!#8D&k!#8D2l!#8D+m!#8D=k!#8D,!#;^&nQ7f!#8D+l!#8DE!#8G%\!#8G8[!#8G3oO2S7p!~b&T!~b%!#8O$[!#8O%^!#8O$!#6g:Y!#6g2qO3S7rQ2J!xk'r!#8t+!%-Z$S7s!#8t~!#8t/!tX&WO3S7tQ2L!#8L%u!#8D3o!u4%v!v%&Z!v%&B!v%&!#{a%6!#dW5!#EO%w!#8D%[!#8D$7CO!#8D3!%j3$7x!t2&\!t2&D!t2&|!t2&gO!#8D6[!#8D'[!#8D&y!so&]!so&E!so&}!so&hO!#8D3!tQ&!#Xb%!#8L$Y!#8L%[!#8L%^!#8L%!#8D0V!#8D<{!#4A2b!#4A8!y+&f0Q!xp%Q7l!~G1{!#877!%r_$S7|!s|@!sS&\!#87%}!#87&!t1Co!tzC!s~'2J!#87&!syB!#8+:!sy%d!shG@!sh=!#7z$!sg<!#7z1Y!sQ3!#7z=K!#7z,K!#40%~!#7z%Y!tN$YQ7~!~5'Y!#7z+YQ7~!#7z;n!#5w$8!~L17_!#7z2YQ7n!#7z/:oS81!t?$KQ7~g01<N!#7z+81!#7z%=m!#I$C!#7b+82!#7b$83!ti$l!ti&4!#7b%82!#7b183!#7b'84!#7b<8!$I&';!sj$dO3S85Q80!#7b'83!#7bH!#7e%]!#7e8\!#7e286O2S8!$9'%!#7m$Y!#7m%[!#7m%^!#7m$!#7e:Z!#7e188!#4u%qO3S89Q2L!x^&89!#7m'!s=$O2S8:!#7m~!#7m+!tU&WO3S8;!#7_286!u-%<O3S8=!u~$!$4E%!#7j$[!#7j%^!#7j$!#7b1!#G'$8>!uk&w!#7b%[O!#7b3!%{>$8?!w2&x!t2&\!t2&D!t2&!#w&/!#7b'\!#7b'!%z8$2S8@!so&y!so&]!so&E!so&!$-a/!#7b$!tQ&A!s`&!#Zg%!#7j$[!#7j%^!#7j%!#7b0W!#7b;8B!#4%2}!zh8!xy'f0Q!xe%Q83!xf0!so4!#65'!yA$C!s|@!sS&]!yy$!#7_%!t-Do!twC!s{'2L!ur&!syC!#7_9!sy&d!shG@!sh=f0!sg@!#7_1u!sQ3!#7_1XQ7uQ4LQ7uQ5V!#7:&u!#Y[&q!#Y[,q!#4?%D!#7T%uQ5V!#7T:85!#5i%E!#9V1!#7T2uQ85!#7T/?LS8FQ5VQ8DQ5Vg01@k!#7T,F!#7T%BJ!#h^E7iO1S8G!#7\+H!#7\%I!tq$3!tq&J!#7\&H!#7\2I!#7\+J!#7\=H!#7\,H!vC&KQ8E!#7\+I!#7\K!#7_%^!#7_8]!#7_3!{{$!$9b%!#7g$Y!#7g%[!#7g%^!#7g$!#7_:[!#7_2!$9u%!#7g$L!#7g%OQ1H!#7g&!&bQ&!s1%HO2S8P!#7g~!#7g%!tR%!#7Y/!}F$S8QO3S8R!ux$<O3S8S!u{$!$NU%!#7d$^!#7d$!#7\1!#FC$8T!uh&>!uh&wO!#7\3!&2N$8U!w/&?!w/&!$F/%!#7d$^!#7d%!#7\3]!#7\']!#7\&V!so&@!so&y!so&]!so&EO!#7\3!tQ&W!s`&A!s`&!#\=%!#7d$^!#7d%!#7\0X!#7\<X!#6k7!&8Y$S8Y!#438!x{&f0Q!xg%Q8I!#4;0!s|387!so@!tD&^!tD&Z!#7_&!s|B1u!tmDMO2S8[!tpG<!sr=!#6n$!sg<!#6n08=!sQ3!#6n06?Q8=!t%$=Q6>!|a'=Q!#6T&!s=$!#6T;K!#4a%!$0208B!#6T18=Q8K!#6T/CiS8]Q6>Q8DQ6>g01EH!#6T,]!#6T%Fg!#G&B!#6L-^!#6L%_!ti$I!ti&`!#6L&^!#6L2_!#6L+`!#6L=^!#6L,^!#6L%aQ8\!#6L+_!#6LN!#6O%_!#6O8^!#6O3bO2S8c!|s&!$:E%!#6W$[!#6W%^!#6W$!#6O:\!#6O2!$;e%!#6W$L!#6W$!#4x2b!sQ%eO3S8fQ1U!y/'f!#6j+f!$G+$8g!#6j~Q4L!t8%Q!#6T$h!uu$<O3S8i!ux$!$Jy%7Z!#6L4!#E,%j!ue&T!ue&>O!#6L3!&>#$8k!w+&U!w+&?!w+&!$_/%!#6T$!#6L3^!#6L'^!#6L&l!so&V!so&@!so&y!so&]O!#6L3!tQ&m!s`&W!s`&A!s`&!#ZE%!#6T$!#6L0Y!#6L<n!#3\2Z!#3\8!xP&f0Q!x<%Q8_!~/1n!#6?I!yA,!{J&rO2S8o!#6?&!s|B!#6?:!xn%[!tfG<!sh=!#65$!sg<!#651S!sQ3!#651VQ8S!t%$SQ6!|++S!#65+SQ6U!#65;a!#4J%!$`r08X!#652SQ8a!#65/HFS8qQ6UQ8DQ6Ug01Ie!#65,q!#65%KD!$LSH7hO1S8rO1S8s!#6E+t!#6E%u!ty$_!ty&v!#6E&t!#6E2u!#6E+v!#6E=t!#6E,t!#6E%wQ8p!#6E+u!#6EQ!#6H%`!#6H8_!#6H3xO2S8!#b9%!#6P$Y!#6P%[!#6P%^!#6P$!#6H:]!#6H2z!#3a%!$<[%8!$;N/!#6H%x!sQ%{!tF&eO3S8|Q1Y!yJ'|!#6P+|!$Gh$8}!#6P~!t5%!#6M%~!ur$<O3S90!uu$v!#6E4!#Cn$9!$nr%!#6M$L!#6M$!#6E1!&F1$92!ua&k!w%&U!w%&?!w%&!$[L8_!#6E'_!#6E%9!$oQ%!#6M$Y!#6M%[!#6M%^!#6M%!#6E0!tQ&!$fG%!#6M$Y!#6M%[!#6M%^!#6M%!#6E0Z!#6E;95!#3l2!#TP9!xE&f0Q!x1%Q8u!x20!so57!so@!#6E%`!#6E$96!#6E&!s|B!#6E:!xf%[!tfG<!sh=!#6E$!sg<!#6E1i!sQ3!#6E1mQ8i!t%$iQ6l!{y'i!#6E+iQ6l!#6E;w!#4J$97!#7z1!#6E2iQ8w!#6E/LcS98Q6lQ8DQ6lg01NB!#6E+98!#6E%Oa!#ETC!#65+99!#65$9:!ti$u!ti&;!#65%99!#6519:!#65'9;!#65<!s}$!#65%99!#65$9<Q97!#65'9:!#65T!#68%a!#688`!#6829=O2S9>!|b&!#`g%!#6@$[!#6@%^!#6@$!#68:!&O\,S9?O2S9@O2S9A!#3Z%z!#3Z%!$=<59=!~j%!$=<%!#6F$Y!#6F$9CQ1[!yK&9!'hG&!s1%[O2S9D!#6F|!tI%8QO3S9E!uu$<O3S9F!#6;2!#C]$9G!u_%!#6C$L!#6C$!#6;1!&Um$9H!u^%!#6C$Y!#6C%[!#6C%^!#6C%!#6;3`!#6;'`!#6;&I!so&!$kR%!#6C$[!#6C%^!#6C%!#6;0!tQ&J!s`&!%#6%!#6C$[!#6C%^!#6C%!#6;0[!#6;<K!#3b196!zn8!x:'f0Q!w~%Q9:!#3j0K!#6;H!y'-!{J&rO2S9L!#6;%!s|C!#6;9!x^&[!tfG<!sh=f0!sg@!#6;090!sQ3!#6;073Q90!t%$0Q72!{n'0!#6;'!s=$!#6;:9<!#4P%M!#7p1!#6;190Q9<!#6;/Q@S9NQ72Q8DQ72g01R_!#6;,!$>o&T>!#d?E8rO1S9O!#6C+P!#6C%Q!tq$!$@g%9R!#6C&P!#6C2Q!#6C+R!#6C=P!#6C,PO2dO3Q9M!#6@+Q!#6@W!#6C%b!#6C8a!#6C3SO2S9!$?1%!#6K$Y!#6K%[!#6K%^!#6K$!#6C:_!#EU19U!#3\%A!#3\%!%1_/!#6=%!$=K$9!#`n%!#6E$Y!#6E%[!#6E%WQ1^!yU'W!#6E+W!$ID$9X!#6Ey!tF%8Q!#EI4!#CL%YO3S9Z!uY$G!uY%9!$k+5!&cX$9[!uX&H!uX%!#6?$[!#6?%^!#6?%!#673a!#67'a!#67&!$?b%!#6?$Y!#6?%[!#6?%^!#6?%!#670!tQ&!$?S%!#6?$Y!#6?%[!#6?%^!#6?%!#670\!#67<^!#672L!#3^8!x+&f0Q!wp%Q9Q!~11^!#67I!xu,!{>&r!#tb'!syC!#64:!xP%[!tcG<!sh=!#64$!sg<!#641F!sQ3!#640!$+H$7I!$+K&!$%p%9_O3Q9F!tB$F!$Lw$U]S9`!wt%g01VdS9aQ4N!#@c/ZO2S9bQ1CQ2GO1S9cO2S9d!y^%eO1S9f!#6z7Q!#5/%g!#8W1!$Np$WoS9h!#7#+!uF1g01Y9Q7I!u8'0Q1PO1S9i!%M7+!s2$!#DY%jg01ZXS9kQ4NQ9dO2S9lQ9eg01[o!#7\$g01]NO2S9mg01]n!z''A!xE$@Q5cg01_MS9nQ!+xV%8!#7S&oO1S9pg01_mS9qQ2Op,1mQ5^f0g01a3S9rQ9iQ1BQ!tk'!%aa$g01a[S9sQ!s%'g01b!+v%+9tO4S9ug01bYS9vQ9oQ!u4%!#5^-!w>$wQ!w6%!#Sh$9y!y#'S9z!zU'!#5`&9@!v1$O2!uL&9pQ!u$+f0Q!tB%{Q!sj,!sg$>Q4MQ9d!ws&|Q1>!sb3!#6j,gQ1nf0O2!t7'9tO4!sw$i261z!s|$6Q1Gg01c;S9}Q1>g01cWS9~g01d7S:0O1Q9nQ:0O1g01dcQ1>f1O2S:1g01eAS:2Q1>!sB$e_S:3g01fCS:4!s;'fnS:5g01gMS:6Q:6g01gmS:7g01hMS:8!t?%i8S:9Q1>Q!s+$g01i[S:!ua$!#LF-!+c^/!s5+!s+%W!wp'!s$5S:;O2S:<g01j>S:=!t6$!t'%hO2S:!s4'4NO2S:?O3O3Q!sL/!w-$:@g01ja!s\$3O2S:AO3S:BO3g01kDS:CQ!u7-!s+'<!t6'mO2!s{,AQ:@!t3%!sC$22O2S:DO3O4g01kkS:EO7g01lKQ!ve&Q:7O2S:Fg01lmf0f2!|1+m_S:GO2S:H!{{$Sg01n?f0f2O2Q:GO3dg01nk!t4%f1O3O4S:Ii274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x!%R5$!uE%@!s+$!yt$:!#?F$h!v\&JO2Q4MQ5`f0O2S:KO2!zD'!sQ$1m!sF$f0!vs$!zT'3pB112:f0!|[,`!|[$!|X%:LO1i2;7__arith!td$;i2<;liafast_de!u0%<!th01dQ:JO2S:M!t`%Q!#5X$!{|+Q9|!tO+S:NeQ:NQ5s!sf&!s[,!}}$Q!|r;!|i$!}^$:OQ!~u/:!$/'%!|p%g01oJS:P!s_$4NQ9xp,4HimgQ1GQ9}Q9~Q!|w120aS:Q!xl&!|p'21?S:R!y+,5Q!|a$Q:7Q:3!s=98!z0$Dg021cS:SQ:?O4Q:EO7S:T!s[B?g022JS:UQ:@!s[&O7Q:FQ:I!yP%!yD%!y;%Q1?g0231S:VQ22!x{&Wg023MS:XQ4N!x_&f0!x,'=7!x,&!s7$=S:Yg023iS:ZQ9wO1O6!wo,4MQ9x!yH/f0O6!#Gw%9?g0257p!#R3%6Q5^Q9A!sL$g026HS:[!#6e'6S:\Q1AQ9!+0n$g027OS:!#Aa$g028aS:^g029AQ16Q15O1S:_Q1<O2S:`g029aS:aQ!s9$!#Sa%4Q:^Q:`Q!s=,[Q8Q!s=6YQ8e!s=6UQ8{!s=6HQ9B!s=5!#W0$!s=5JQ8z!s=6EQ9A!t&6^Q87!u-9M!u-9c!u-9y!u-9>O4!{3$`O1S:bO3!s$9S:c!#H+$9AQ9mQ5bQ5dQ9vQ1<Q9AO2O2S:dO6O6g02:AS:e!#>d$Q:YQ:ZQ9bO1O4S:fOA!#^E@!#O$,:g!#B,$:hQ9g!#Nu%:g!#Nu1:h!#Nu+g!#Nu<!sr$!#Nu%:g!#Nu%g!#Nu':hQ!#NuY!#Nx%c!#Nx8b!#Nx2:iO2S:j!#IS%!$Ub%!#O$$[!#O$%^!#O$$!#Nx:!'&R02S:k!#Nx%U!#LE%AO!#Nx3:i!sQ%!#yB%!#O$$Y!#O$%[!#O$%^!#O$$:m!xR$!#F'%Q!#E~$!#5o%1S:n!#N}t!t@%!#Nr-!#\'$:o!uP&YO3S:p!uS$GO!#Nr3!'/q$:q!uR&[!uR&H!uR%!#Nz$^!#Nz%!#Nr3b!#Nr'!'/1$2S:r!so&!$V8%!#Nz$[!#Nz%^!#Nz%!#Nr0!tQ&s!s`&!$V%%!#Nz$[!#Nz%^!#Nz%!#Nr0]!#Nr;:t!#M-2!#J[$2;ZS:u!w^&9xO2S:!&Sr$:w!{&8!v|$f0O3Q:h!w~0!t/-!#Ld1Z!sQ3!#Ld7eQ!#LV$ZQ4LQ9Z!s7$!#Ki7:h!#Bl%x!#N41Q5eQ!#Kd-!tF1g02<^Q7e!t#$jQ!#K2%2>=Q9mg02?\!#J}+9zQ!#8s%!'Pz%!#8n$b!#6^6Y!#6^8Q!#6^8e!#6^8!#8O6U!#8O71HQ9V!#8f8!#8O6J!#8O72EQ9U!u-9M!u-9c!u-9y!u-9>!u-9TO4Q!#8^<O3!#[y&Q9mQ!#8J$Q!#8/B!#~s02RO1S:yO1S:zO1S:{O1S:|!#8O+}!#8O%~Q:x!#8O&}!#8O2~!#8O':x!#8O=}!#8O,}!#8O$:x!#8O+~Q!#8O\!#8R%d!#8R8c!%mv,;0!#8U$;1O2S;!#z{%!#8]$Y!#8]%[!#8]%^!#8]$!#8U:!'4F02S;!wT&!#8]$L!#8]$!#8U1!tD%4O2S;!%j}%!#8`$Y!#8`%[!#8`%^!#8`$!#7;1!#]/$;6O3S;7!t9$!#8Zr!s}&!%d8%9YO3S;8!#8=2!':5$;9!u7&q!u7&[!u7&H!u7%!#8E$!#8=3c!#8='c!#8=%;:!so&r!so&!$Vk%!#8E$^!#8E%!#8=0!tQ&;!s`&s!s`&!$V\%!#8E$^!#8E%!#8=0^!#8=;;<!#8=1!#7u9!vB$!#7u$~!wA0!sg-!#7u0:p!sQ3!#7u7~!#7u$:pQ4LQ:p!s7$!#7u8~!#7u$;=!#9E1!#7u1!tF2g02A;Q7~!t#$!#7u+BZ!#7u$D9!#7u5:p!&?n$!#7u$c!#6+6Y!#6+7:o!#6+8e!#6+8!#7u6Y!#7u8U!#7u71HQ:l!#847!#7u7J!#7u72EQ:k!u-9c!u-9y!u-9>!u-9T!u-9j!#84C!#E/&!#86M1Q!#7n,;>!#7n$;?Q;=!#7n%;>!#7n1;?!#7n';=!#7n<!sr$!#7n%;>!#7n$;=!#7n';?Q!#7n_!#7q%e!#7q8d!#7q-@!#7q%AO2S;!$#9%!#7y$Y!#7y%[!#7y%^!#7y$!#7q:b!#7q2!%=b%!#7y$L!#7y$!#7q2!tD$DO2S;!%<u%!#7y$Y!#7y%[!#7y%^!#7y$!#7q1!#F-$;F!t6&6O3S;G!t9$!#7yo!sz&!%~~5!'KI$;HO3S;I!u4$9!u4&q!u4&[!u4&HO!#7n6d!#7n'd!#7n&!$#P%!#7v$Y!#7v%[!#7v%^!#7v%!#7n0!tT&K!s`&;!s`&s!s`&!$Vn%!#7v$!#7n0_!#7n<L!#7nIG!$c4&;?!#7n0L!#7n9;8!sQ3!#7n65V!#7n$;8!t4$8!s7$!#O3,1!,NG$!&KE$;MQ;0!v]%NO1S;O!#8>6;?!#8>%!%-60;<!#8>1!tn2g02EX!&8[%9jQ9kQ!t<&S;QQ;Ng02G7!#8I$HV!vI&;5!~F$!#`A$u!#`$+;MQ;@!tu%!%m?'S;S!#k_2;4!#em$;T!#kb/{Q!s\,!#`H%1>!#`K2Q:!#`A'!#_HA!#gQ1!#gD$!#hD&;MO2S;UO3O3Q:BO3Q!#h1As!#h1/g02J5!s1$?!,i\&!wn$!#7&%!#h=$Q:E!#``<!#fmA!tm%VO2Q!#fc4s!#fc&4OO!#fc5!#5Z'e!#5Z-WO1!#aQ$!#fI8;VO2S;X!#el%!z%%Q;TO3S;YeQ;Y!#f9+!sK,!xW$Q!#f9'!#ex-;MQ;WO!#ex,Q!#es%!y7$!#es?Q!#en1Q!#eiXQ:SQ;U!wK+!sS?;UQ!#e\KQ!#eW$;MO2Q:XQ;M!#eO1!#eD%;Zg02JXS;[!#4l&6!vZ$D!#e625^Q;!&Ep$Q:[!{~'O6S;\Q1AQ;8!&=/$!#B4$d!#@C6!#B46J!#B472EQ;6!#@C8!#B46[!#B48Y!#B48U!#B471HQ;5O!#BK7U!u-9k!u-93!u-9y!u-9>!u-9T!u-9j!u-92O!#BKD!#:G$;5!#e<2;5!#5Z$]!#B`$e!#6O$Q;ZQ!y#%cO1O4S;^!#T0C1Q:{O1S;_!#C$+!,mu%;aQ;P!#C$&`!#C$2a!#C$+P!#C$=`!#C$,`!#C$%P!#C$+!%D98!s%Rp+01f!#C'/;W!#Bn%bO2S;!$c'%!#Bv$Y!#Bv%[!#Bv%^!#Bv$!#Bn:c!#Bn2!$c'%!#Bv$L!#Bv$!#Bn2!$c'$;!%wj%!#Bs$Y!#Bs%[!#Bs%^!#Bs$!#Bk1!#P\%!%wj%!#Bs$L!#Bs%gQ1H!#=U/!#5Y+1S;h!#C3k!t7%!#C$-!'e}$;!%wS%!#C0$j!uI$9!uI&q!uI&!%'N/!#C$'e!#C$'e!#C$&!$cY%!#C0$Y!#C0%[!#C0%^!#C0%!#C$0!tT&!#i-%!#C0$Y!#C0%[!#C0%^!#C0%!#C$0`!#C$<m!#e/6Q!#e&$!#?Q%S;!'Pz$;!$Sd8!vM$!#CC$!&SV0!t&-!#CC1I!sQ3!#CC66>!#CC%I!t4$IQ6>Q!#Bs9!$`E%;!$`E0;L!#Bs2!tF1g02L1!&<M%9jQ!#Bh&MP!#Bh$No!#Bh+;SQ!#8}%!&9b%!#8}$e!#5+6H!#747!#8}7J!#8}72EQ;F!#747!#8}7[!#8}8Y!#8}8U!#8}71HQ;E!u-9k!u-93!u-9C!u-9>!u-9T!u-9j!u-92!u-9!v2$!#9<C!|C&5Q9mQ!#9'%!#8kB1Q!#8c-!,|4%;rQ;p!#8c&q!#8c2r!#8c+p!#8c=q!#8c,!%/S$Q;!$eF+;rQ!#8ce!#8f%!#4z-!#Tk,f!#w22;sO2S;t!vE&!$e[%!#9$$[!#9$%^!#9$$!#8x:d!#8x2u!#7k%!$e[%;!%J~/!#8x%s!sQ%!%L3%!#9$$Y!#9$%[!#9$%^!#9$$!#8x1!#Qf%!%L3%!#9$$L!#9$$!#7d1!'sJ$;xO3S;y!t5$!#8zi!st&!%z^%!#8e$z!u-$9!u-&qO!#8]6f!#8]'f!#8]&!$hT%!#8e$Y!#8e%[!#8e%^!#8e%!#8]0!uM&!%}_%!#8e$Y!#8e%[!#8e%^!#8e%!#8]0a!#8]<}!#8]1!#8B:y!$qn&;r!#6r0}!#8B:j!sQ3!#8B7U!#8B%j!t4$jQ6U!#8B:!&R'%;!#fw1m!#8B2!tF1g02PN!&?3%!#8B,Qm!#8B$SL!#8B6j!&<,$!#8B$f!#4I6H!#4I8i!#6Q7!#8B7J!#8B72EQ;f!#6Q8!#8B6[!#8B8Y!#8B8U!#8B71HQ;e!u-93!u-9C!u-9d!u-9T!u-9j!u-92!u-9!#yR8;cO!#8YH!|9&!#8[N!#JK'zO1S<0O1S<!$B=+<!$Kr%<3Q;~!#8k%<!%NY2<!%NY+;~!#8k<<!%NY,<!$JL$Q;~!#8k'<!%NVL!s%Dp+01h!#8n8g!#8n2<4O2S<!#v$%!#8v$Y!#8v%[!#8v%^!#8v$!#8n:!'yr02S<6!#7a%u!#7a%!$h35<4!sQ%!%P?%!#8v$Y!#8v%[!#8v%^!#8v$!#8n1!#GT$<!%P+%!#8v$L!#8v$!#8n1!'~Y$<!#vC%;xO3S<:!t5$!#8vf!sq&!%}l%;HO3S<;!u'$9O!#8k6g!#8k'g!#8k%<!&+@%!#8s$Y!#8s%[!#8s%^!#8s%!#8k0!uJ&=!s`&!&$m%!#8s$[!#8s%^!#8s%!#8k0b!#8k;<>!#8kH!uh$f0O3Q<!%J/0!sg-!#8k1z!sQ3!#8k7l!#8k%zQ4LQ;zQ6l!#8k9<!%H@%<!#gt1}!#8k2!tF1g02Tk!&B<%!#8k,VJ!#8k$Wi!#8k6z!&?;$!#8k$g!#4r6H!#4r8i!#4r8x!#6z8F!#6z8f!#6z8w!#6z7!#8k7[!#8k8Y!#8k8U!#8k71HQ;v!u-9C!u-9d!u-9u!u-9j!u-92!u-9!#zH8;c!u-9tO!#9&J!|J&!#JaP!#8t-@!#8t%AQ<?!#8t&@!#8t2A!#8t'<?!#8t=@!#8t,@!#8t$<?!#8t+AQ!#8tk!#8w%i!#8w8h!#8w3BO2S<C!#4#$!#9#$Y!#9#%[!#9#%^!#9#$!#8w:f!#8w2D!#7j$!#9#$L!#9#$!#8w2B!sQ%!#xN%!#9#$Y!#9#%[!#9#%^!#9#$!#8w1!#Gn$<!#xN%!#9#$L!#9#$!#8w1!+8y$<G!t2&!#wL%!#9#$H!t5$!#9#c!sn&!&$Z%!#8|$I!#8t5h!#8t'h!#8t&!#xB%!#8|$Y!#8|%[!#8|%^!#8|%!#8t0!uG&!#xB%!#8|$Y!#8|%[!#8|%^!#8|%!#8t0c!#8t<L!#8tIH!$vu&<A!#8t0!#xB:<;!sQ3!#8t672!#8t$<;!t4$;Q72!#8t:A!#8t%!$vh0<>!#8t1!tF2g02YH!&E^%!#8t,Zg!#8t$\F!#8t5<!-7d%!#8t$h!#4{6H!#4{8i!#4{8x!#4{7<9!#7'8f!#7'8w!#7'7<8!#7'7!#8t7[!#8t8Y!#8t8U!#8t71HQ<7!u-9!$UC8!#8t62EQ<!#q08!#8t7[!#8t8Y!#8t8U!#8t%!u-5!v2$!#93I!|[&!#K;Q1Q!#K3$N!#9=+!&<s%<PQ<M!#9=&!&<h2<!&<h+<M!#9==!&<h,<!&<h%<QQ<!$|r+<!&<hF!s%Pp+01j!#9C8i!#9C3RO2S<S!#4N%C!#4N$!#9K$[!#9K%^!#9K$!#9C:g!#9C2!%_j%!#9K$L!#9K$!#9C2!,n:$<!%_k%!#9K$Y!#9K%[!#9K%^!#9K$!#9C1!#HF%V!t3&!#n~%<!%T8/!#7h$!+Ip$<!%_L%!#9K$Y!#9K%[!#9K%X!t5$!#9K`!sk&iO3S<Y!#9@5i!#9@'i!#9@&ZO3S<[!te$!#n]%!#9K$[!#9K%^!#9K%!#9C0!uG&!$}<%!#9K$Y!#9K%[!#9K%^!#9K%!#9C0d!#9C<]!#9CIX!$z+&<!$0g0!sg-!#9C1I!sQ3!#9C1XQ<I!t%$IQ5Vg02]eS<^Q1A!s7%O2!s1&1!$zK$A!|V'5Q2A!|V&_!uJ%!#9o5!$y]%<`!#;?1Q5eg02^mS<a!#9t+IQ<!$y]/2`8S<b!$2k%<_g02aW!%1^+<bO1O2g02c6!%@sB!#3Z-c!#3Z%d!tn$!&81%<e!#3e&c!#3e2d!#3e+e!#3e=c!#3e,c!v5&fQ<`!#3e+d!#3er!#3h%k!#3h8j!#3h3gO2S<!&q7%!#3p$Y!#3p%[!#3p%^!#3p$!#3h:h!#3h2i!~[&!%]-%<!%kr/!#3h%g!sQ%!$cB%!#3p$Y!#3p%[!#3p%^!#3p$!#3h1!#C:%!$c/%!#3p$L!#3p$!#3h1!+S[$<!#x~%!#3p$Y!#3p%[!#3p%^!#3p%mQ1HQ!{F&m!-[I%!s1$2BO2S<nO!%30]!t'%!#3}1j!#3}'j!#3}&oO3S<p!tz$ZO3S<q!t}$!#j$%!#40$^!#40%!#4$0!u_&!$bJ%!#40$Y!#40%[!#40%^!#40%!#4$0e!#4$<s!#4$1<W!#4$8!vX&f0Q!vD%Q<d!~41!so3!%1<$!+[O$S<t!s|@Q<lf0O2S<u!t#?S<v!#}T/!#7u,S<wQ!sD+<Z!t;=!#6;$!u1<!#6;1[!sQ3!#6;06?Q<[!t%$[Q6>!yn'[!'?E$!s1%1!-cI'!-k,$!#6;%!s7&!#31%x!#6@;f!#4P%y!#8<1Q5eQ!#6;-[Q<f!#6;/dUS<z!#~3%<xg02f4!#6;,z!#6;%gS!&G^K:yO1S<{O1S<|O1S<}!#6S+~!#6S$=0!u%$!%-,%=1!#6S&~!#6S1=0!#6S'=1!#6S=~!#6S,~!vH%=2Q<y!#6S'=0!#6Su!#6V%l!#6V8k!#6V2=3O2S=!%ZM%!#6^$Y!#6^%[!#6^%^!#6^$!#6V:!+X,02S=5!#5I%i!#5I%!%]?/!#6V$=3!sQ%!'Bf%!#6^$Y!#6^%[!#6^%^!#6^$2EQ<!#y4%!#6L$L!#6L$!#6D1!+\Z$=!#hP%!#6L$Y!#6L%[!#6L%^!#6L%!#5<3k!#5<'k!#5<%=8O3S=9!sr$!{}$!s2$!{}%=9Q2DO2S=!&9]\!t$&oO3S=;!tw$ZO3S=<!tz$!#gV%!#6I$!#6A0!u\&!#gV%!#6I$Y!#6I%[!#6I%^!#6I%!#6A0f!#6A;=>!#6AH!v+'f0Q!up%Q=!uq1!so4!#6A$!+ep$S=?!s|?u!su?S=@!ti'wQ!s2,Z!sw=f0!tm@!#5}1q!sQ3!#5}1VQ<qQ4LQ<qQ6!x~'!s2$!#5}%q!&gD==2!#3V%!#Y41s!#5Y2qQ=2!#5Y/i2S=B!#{J%7Ig02jQ!#5Y+=!'J5%2l0!#DnC!#5A+=!'J5%=D!ti$!%4K$S=!'J5&=!'J52=!'J5+=!'J5==!'J5,=!'J5%=FQ=A!#5A+D!#5Ax!#5D%m!#5D8l!#5D3GO2S=!%[%%!#5L$Y!#5L%[!#5L%^!#5L$!#5D:j!#5D2I!#4I$!#5L$L!#5L$!#5D2!'I8$=!#a0%!#5L$Y!#5L%[!#5L%^!#5L$!#Dt1!#Ai$=K!#5V%!#ut%<!#O=/!#4q$!+kY$=L!t2&!#e/%!#5^$[!#5^%^!#5^%!#5V3l!#5V'l!#5V&!&8Q%!#5^$N!sr$!#5^$N!-T}%!s1$2EO2S=O!#5^X!s}&oO3S=P!tt$ZO3S=Q!tw$!#d55!uY&R!th&!#d5%!#5[$[!#5[%^!#5[%!#5S0g!#5S<S!#5SI!uy&f0Q!ue%Q=!'H20!so5w!so?u!shGZ!sh=!#57$!sg<!#570=<!sQ3!#571mQ=<!t%$<Q6l!xW'<!':|$!s1%!&dJ<=!'Ih%=T!#6l1!#571=<Q=!'Ih/2mOS=U!#wn%7eg02nn!#57,U!#57$30M!%]_E<|O1S=V!#5?+W!#5?%X!tq$!'I`%=Y!#5?&W!#5?2X!#5?+Y!#5?=W!#5?,W!#5?%ZQ=T!#5?+X!#5?{!#5B%n!#5B8m!#5B3[O2S=!#[,%!#5J$Y!#5J%[!#5J%^!#5J$!#5B:k!#5B2]!#5B%I!#45$=!'${/!#5B%[!sQ%!&qt%!#5J$Y!#5J%[!#5J%^!#5J$!#5B1!#@j%_!t3&K!#5B%!#r?5!+xO$=!'Lv%!#5J$Y!#5J%[!#5J%^!#5J%!#5B3m!#5B'm!#5B&a!so&!&7D%!#5J$b!sr$!{q%b!-Qv%!s1$2JO2S=c!#5JU!sz&oO3S=d!tq$ZO3S=e!#5?2!uV&f!te&R!te&!#`1%!#5G$^!#5G%!#5?0h!#5?<g!#5?I!un&f0Q!uZ%Q=X!~71g!#5?I!so%u!shGZ!sh=!#5?$!sg<!#5?1Q!sQ3!#5?073Q=Q!t%$QQ72!xL'Q!':i$!s1&!&ag;=Z!#3L%!%860=S!#5?2QQ=!wB-g031lS=i!#t9%7~g033K!#5?,i!#5?%4j!#CPB!#57-j!#57%k!ti$X!ti&l!#57&j!#572k!#57+l!#57=j!#57,j!#57%mQ=h!#57+k!#57~!#5:%o!#5:8n!#5:3nO2S=o!|6&!#\?%!#5B$[!#5B%^!#5B$!#5::l!#5:2p!#4,%]!#5:%!$vA/!#5:%n!sQ%!%At%!#5B$Y!#5B%[!#5B%^!#5B$!#5:1!#@Q%r!t3&!'of%=KO!#5:3!$Z&$=!%AU%!#5B$Y!#5B%[!#5B%^!#5B%!#5:3n!#5:'!sm&tO2S=!'MO%!#5E$Y!#5E%[!#5E%v!su$!{w%v!-O]%!s1$2LO2S=w!#5ER!sw&oO3S=x!#572!td&yO3S=z!tb$f!tb&R!tb&!#aC%!#5B$!#5:0i!#5:<{!#5:I!uc&f0Q!uO%Q=k!~21{!#5:I!so%u!shGZ!sh=!#5:$!sg<!#5:1e!sQ3!#5:05XQ=e!t%$eQ5V!xA'e!#os'=e!#os&4!#os,4!~J&|!#5T;m!#3i%}!#711!#5T2eQ=m!#5T/6IS=~!#on%=|g037h!#5T,~!#5T%9G!&A&H<{O1S>0O1S>!$6q+>!$Hg%>3!ty$k!ty%>!&pM&>!$Hr2>!$Hr+>!&pM=>!$Hr,>!%l@%>5Q=}!#5d'>3!#5d~!s%%p+020!#5g8o!#5g2>6O2S>!#^C%!#5o$Y!#5o%[!#5o%^!#5o$!#5g:!,0202S>!$H$%!#5o$L!#5o$!#5g1>!&oQ$>!$H%%!#5o$Y!#5o%[!#5o%^!#5o$!#5g1!#@y$>:!t3&r!t3&!+1?/!#5&$!,4q$>!%?#%!#5o$Y!#5o%[!#5o%^!#5o%!#5g3o!#5g'o!#C{%>!$H<%!#5l$Y!#5l%[!#5l%^!#5l$>=Q!#p~'!s2$!|Q%>=Q25O2S>>!#5lO!st%!#5^-!uJ&?O3S>@!t\$yO3S>A!t_$f!t_&R!t_&!#`c5j!#5a;>!&lo2=!%xp8!uX'f0Q!uD%Q>!$Hp0>!&pM8!,?M$S>C!s|@Q><f0O2S>D!t#?S>E!t&'!v:%6!#8r+>FQ!sD251Q=t!sJ/O2S>G!tU=f0!uK@!#6[1z!sQ3!#6[06?Q=zQ4LQ=z!#p@+!s2$!#6[%z!#6[&8!#6[,8!#3A%H!#6[:>!&oD%>!&`x0={!#6[2zQ>!&oD/3:fS>J!#p6%>Hg03<E!#6[+>J!#6[%=d!#E1B!#6K-!/[i%>L!ti$!$Mz%>!$42&>K!#6K2L!#6K+!$42=>K!#6K,!''L%>NQ>I!#6K+L!#6K~!#6K$!#6N%1!#6N720!#6N3!s'$!+$\%!#6V$Y!#6V%[!#6V%^!#6V$!#6N:n!#6N2Q!#5A$!#6V$L!#6V$!#6N2O!sQ%!#^$%!#6V$Y!#6V%[!#6V%^!#6V$!#6N1!|D&S!t3&:!t3&!$g~/4u!ub$!sP%!&5#%!#6V$Y!#6V%[!#6V%^!#6V%!#6N220!#6N&!sm%O2S>!$6D%!#6V$Y!#6V%[!#6V%^!#6V%!#5U/!tQ'VO3S>WQ!#py'!s2$!#6h%!-8t$S>!&4rM!sq%!#6S$Y!tY$yO3S>Z!t\$f!t\&!vy$!#6K0k!#6K<[!#6KI!u;&f0Q!u#%Q>!'U&0!so41A!z5%!u[%\!s|>!#6A$!su;S>]!sx&>FQ!s2,G!sw=!#5m$!tm<!#5m0>A!sQ3!#5m1VQ>A!t%$A!#p0+!s2$!x5&A!#5m&;!#5m,;!~c&^!#5m;!%vK$S>!&`X0>B!#5m1>AQ>N!#5m/?CS>`!#pJ%>^g03@b!#5m,`!#5m%BA!#b9E!#EB$a!#5u+b!#5u%c!tq$L!tq&d!#5u&b!#5u2c!#5u+d!#5u=b!#5u,b!v8&eQ>_!#5u+c!#5u~!#5u'!#5x%2!#5x81!#5x3fO2S>!+%Y%!#6$$Y!#6$%[!#6$%^!#6$$!#5x:o!#5x2h!#4k%Q!#4k$>!&oF5>f!sQ%!%0y%!#6$$Y!#6$%[!#6$%^!#6$$!#5x1!#BR%!&ml%!#6$$L!#6$$!#5x11!sP%!%19%!#6$$Y!#6$%[!#6$%^!#6$%!#5x31!#5x'1!#5x&!$7H%!#6$$Y!#6$%[!#6$%^!#6$%!#5x0!tQ&!&ml%!#6$$nQ!#qC'!s2$!|q&!,^{$S>o!#6$I!sn%!#5}$p!tV$yO3S>q!tY$fO!#5u3l!#5u<r!#5uI!u0&f0Q!tt%Q>c!~71r!#5u71!uP&s!s|>!#5u$!su;S>t!#5u,t!#5uAn!#pn&!tm=!#5u1Z!sQ3!#5u1mQ>Z!t%$Z!#pn+!s2$!x&&Z!#5u&=!#5u,=!~c&u!#5u;e!#4&%v!#7l1!#5u2ZQ>e!#5u/C`S>w!#q0%>ug03E?!#5u,w!#5u%F^!#DdC!#5m,x!#5m%y!ti$c!ti&z!#5m&x!#5m2y!#5m+z!#5m=x!#5m,x!v0&{Q>v!#5m+y!#5m~!#5m-!#5p%3!#5p82!#5p3|O2S>!+%-%!#5x$Y!#5x%[!#5x%^!#5x$!#5p920!#5p2~!#4c%h!#4c%QO!#5p4|!sQ$?0!tF&!%-4%!#5x$[!#5x%^!#5x$!#5p0!#Bm%?!&m?%!#5x$L!#5x$!#5p12!sP%2!t2&!%-L%!#5x$[!#5x%^!#5x%!#5p32!#5p'!0'd$2S?!%6u%!#5x$Y!#5x%[!#5x%^!#5x%!#5p0!tQ&!$9p%!#5x$Y!#5x$?5Q!#qq'!s2$!|t%?5Q2>O2S?6!#5xF!sk%>?O3S?7!tS$yO3S?8!#5m2m!#5m;?9!#5mH!t}'f0Q!ti%Q>!$@}0!so4!#5m$2!uE&:!s|>!#5m$!su;S?;!#5m+!s2,G!sw=!#5m$!tm<!#5m1q!sQ3!#5m073Q>qQ4LQ>q!#qD+!s2$!#5m%q!#5m&?!#5m,?!~c%?<!#5m;{!#4&$?!%pz0>r!#5m2qQ>{!#5m/H=S?>!#q^%?<g03I\!#5m+?>!#5m%K;!#DdB!0+\,?!04E%?@!ti$y!ti&A!#5m%??!#5m1?@!#5m'?A!#5m<?!v0+;!sj$!v0$BQ?!%lC+?@!#5m~!#5m1!#5p%4!#5p83!#5p2?CO2S?!+&2%!#5x$Y!#5x%[!#5x%^!#5x$!#5p:1!#5p1?E!#4c%~!#4c%!'aX/!#5p$?C!sQ%!+&#%!#5x$Y!#5x%[!#5x%^!#5x$!#5p1!#Be$?!&lt%!#5x$L!#5x$!#5p13!sP%!$8q%!#5x$Y!#5x%[!#5x%^!#5x%!#5p33!#5p'3!#5p&!&lt%!#5x$Y!#5x%[!#5x%^!#5x%!#5p0!tQ&!$8|%!#5x$Y!#5x%[!#5x%KQ!#rL'!s2$!#5x%!/7V$S?L!#5xC!sh%!#5u$M!#5j2n!#5j%S?N!#5m5O!#5mI!tr&f0Q!t^%Q?!+h_0!so4!#5m$3!u:&P!s|>>D!su?S?Q!#5m,Q!#5mAK!#qw&!tm=!#5m0?8!sQ3!#5m0!+,g/`!$S:,!%[^$S?R!'cA$?8!tN$8Q?RQ5!x9%8Q?RO2Q!&ZW-!+,m'!s2$!sh&S!#6::?B!#4O%!$730?9Q5eg03LZ!#6<'?8Q?B!#6</MfS?UQ?R!s%$Sg03O!#bi,?!$75&P!#bi12Z!tF$@!tF&V!#5o%2Y!#5o12Z!#5o+V!#5o<2Y!#5o+2Y!ue$Q?!$6]+2Z!#5l~!#5l4!#5o%5!#5o84!#5o3WO!#B2%!#5t$Y!#5t%[!#5t%^!#5t$!#5l:!0Bb02!#4\%E!#4\%~O!#5i4!%m0%!t@$!+%_%!#5n$[!#5n%^!#5n$!#5f1!0G}&2JQ!#5k$L!#5k$!#5c1!0Ir'UQ!#5h$Y!#5h%[!#5h%^!#5h%!#5`34!#5`'!sj%!sl'!&lB%!#5e$[!#5e%^!#5e%!#5]0!tK/!$9<%!#5b$[!#5b%^!#5b%XQ1a!|O'X!/A}$!|O4O3O2S?Y!#5m@!sp%!#5_-o!#DK<Z!#4k74!tN$S?[!#3r8!ty&f0Q!tZ%!s|2Q!s|5IQ1;!#g>$2S?\!s|C!t|$!s|E?N!so=f0!sg?g03RCQ2OQ?OO2!~W$!&pO$Q:[!#9/,6Q?!s5$VO6!w\$!/F[$g03SLS?!xK%!$~@5>?!$~@7>!%^48>m!$~@7?4!$~@7?J!%#[7>!&X$8>U!tA9!%_O8?3!tA9I!tA9;!tA9!%^b8>k!tA9!%^b8?!%br8>!%<F5!#A=$!s=5EQ?G!u-99!u-9R!u-9!%/68?0!u-9F!u-9h!u-8>~!u-9E!u-9!&[K8>P!u-9g!u-8>}!u-9DO!%,-N!s$9!}s$eO4O6Q?V!%zn+O7Q<^Q=uQ>FO2S?^g03T_S?_!#|'1S?`O6Q?Pf`!|z&7!,oV$!|u%3!up7?!up9!%z&8!|u8H!|u9^Q=u!w39<!tA9U!tA9!%{E8!|u8^Q=s!tA9;!tA9!%zX8!|u8H!|u8!#YH$!s=5J!|u9E!|u8!#Z_$!u-89!u-9R!u-9!%J{8!|u7!#\]$!u-8!|u7E!|u8!#^/$!u-87!u-9P!u-9!|u7H!|u&!|^`S?aQ2@!|_'!{w%!%=%+23Q?a!zg%!&#O2=!,=~$?bO6O6Q?A!}@0?^Q!|v%:fc!s}%>p!-%2$!|v%2!uq7?!uq9!&G08!|v8^Q=a!w48!|v8Y!|v9U!|v9H!|v9^Q=`!tA9s!tA9;!tA9!&G^8!|v7!#qs$!s=5J!|v9E!|v8!#s2$!u-8q!u-99!u-9R!u-9!%f`8>8!u-9Q!u-9h!u-9\!u-9o!u-97!u-9P!u-9!|v$!|_^S?cQ2>!|]->p!%XV,22Q?c!zN%Q9mQ!|J&>z!|J8>sff!sj&Y!-:V$!|J%1!uE7?!uE9V!v`9!&`^8!|J8Y!|J9U!|J9H!|J9^Q=L!tA9`!tA9s!tA9;!tA9!|J6!$1z$!s=5J!|J9E!|J81^Q=J!u-9^!u-9q!u-99!u-9R!u-9p!u-98!u-9Q!u-9H!u-9\!u-9o!u-97!u-9!|J$!|3\S?dQ2<!|1/Y!%sN,21Q?d!z5%!|1/d!|19\fi!sj&@!-L@$!|1%0!u+7?!vG98!vG9!&{:8!|18U!|19H!|19^Q=!#H08!|18Y!|19U!|19H!|18!$J>$!s=5J!|19E!|181^Q=6!u-9J!u-9^!u-9q!u-9!%TP8=]!u-9p!u-9!%TP8=4!u-9!%VX8!|18U!|19H!|1&!{rZS?eQ29!{p/@!&5\,20Q?e!yt%!{p/M!{p9Cfl!sj%=x!-^H$!{p$1o!v-6<!#Eh8!{p8Y!{p9U!{p9H!{p9^Q<!%k$8!{p8Y!{p9U!{p9H!{p8!$aZ$!s=5J!{p9E!{p8!$bq$!u-86!u-9J!u-9^!u-9q!u-9I!u-9]!u-9p!u-9h!u-94!u-9!%q@8!{p8H!{p&!{YXS?fQ25!{W-=x!&P4-oQ?f!y[%!{W/4!#U:2<WQ<wO2S?gQ?_!$WV%!%T\1S?h!t/&d!&lK-n!v26!{t8Y!{t9U!{t9H!{t9^Q<W!wM8!{t8Y!{t9U!{t9H!{t8!$xM$!yU8!{t7E!{t81^Q<U!u-9!&,c8!{t8U!{t9H!{t8!${b$!u-8I!u-9]!u-9S!u-9h!u-94!u-9!&3{8!{t%!{]VS?i!w_%!#SH2<w!#SH$j!{N$!zk%!%j+,nQ?i!y[%!s_4W!s_%k!s_$=l!#8`0gQ!{c+P!'-#-m!uy6!{c8U!{c9H!{c9^Q<G!w<9!{c7Y!{c9U!{c9H!{c8!%77$!yD7!{c8E!{c81^Q<E!u-9!#iC8!{c8U!{c9H!{c8!%:L$!u-7!{c8E!{c81^Q<C!u-9S!u-9h!u-9!#lf8!{c%!{LTS?l!wF%Q9mQ!{7-P!&+3-mQ?l!y/%!sL$!z|&Y!z|<!0~^%!sc%l!u:6!z|8H!z|9^!%rc71[!z|9Y!z|9U!z|9H!z|8!%MN$!x]7!z|8E!z|81^!%rc71[!z|9Y!z|9U!z|9H!z|8!%PQ$!u-8!z|7E!z|81^!%rc%!u-5C!u-9S!u-9h!u-9!z|$!zeRS?m!w,%!zc2;!&E]-lQ?m!xn%!zc/E!zc8=?fP!sj%<p!-PC$!#HC$k!u$6!zj8^!%zO8[!zj9Y!zj9U!zj9H!zj8!%dA$!xK8!zj7E!zj8!%eX$!u-8!#IG8!zj8U!zj9H!zj8!%gV$!u-8T!u-9i!u-9t!u-9!&7Q8!zj8U!zj9H!zj&!zSPS?nQ2D!#G7,<p!&^F-kQ?n!xO%!zK/1!zK8<tfS!sj&Y!-^9$!zK%j!u|7!v;7[!zK9Y!zK9U!zK9H!zK8!%x9$!x+8!&N[8<!#c?8!&%t7[!zK9Y!zK9U!zK9H!zK82L!&%t7!%{m$!u-8T!u-9!'5q8!zK8Y!zK9U!zK9H!zK&!z4NS?oQ2B!z2/Y!#NC-jQ?o!x6%!z2-<e!z20!&mC';nO2O1S?pg03UeS?qQ;ng03VjS?r!'&0,?sO6Q<!#W`1pQ!s=%?!s=8;~!s=9p!s=9P!tn9:v!tn%tQ?qQ:vQ?r!'QG&O2S?uO6Q;=!sw1tQ!s=$:x!s=89g!s=07JQ1uQ87O2S?vg03X;S?wQ!+t:%S?xO6Q9Lfr!w,%9E!#IT-aQ:cQ1^Q87!#IT287!tl%y!#:?&9E!+$1$?!s_-r!x-'9R!tw1vQ!tE%6fq!sd%8~!#Bb-`!z-6!'Pe7U!'?n8H!&|`7!+IA$!|67!'b67E!'Pe7!+Jk$!|67!'b67Y!'Pe8U!'?n8H!&|`%!|6:S?z!t7%!{Z$!w@+8~!w@/`Q?z!w@/;!w@88ofp!sd&h!#??-_!ty7Q!ty9!&[n88!#6A8!w@8E!w@8!+^8$!w%7!w@8Y!w@9U!w@9H!w@&!w%8S?{!sv%!w#2h!w#/_Q?{!w#-8v!w#9Zfo!sd&R!#;s-^!t`7!#yP6LQ7q!vh9!#pq8!w#71^Q7!$:j8!w#8Y!w#9U!w#9H!w#&!vh6S?|!s]%!vf2R!vf/^Q?|!vf/`!vf9Yfn!sd&;!#8O-]!vO7!#=k6J!vf9E!vf8!,,U$!vO8!$4[8!vf8U!vf9H!vf&!vO4S?}!sD%!vM2;!vM/]Q?}!vM/J!#823oQ7cO2S?~Q?wQ1n!,HI$@0O6Q8Cf8O6Q7}!#6m&7t!#bO$!t%%\!vS7!vj7E!vj8!,Ai$!vS7!vj8Y!vj9U!vj9H!vj&!vS2S@1Q2L!#>],7t!,1f$!uH'@1Q1l!vK+!#et0?~Q!v5$7|!v5%b!#5b&7X!#\y$!sk%[!uv7W!uv9!#zg8!v58Y!v59U!v59H!v5&!uv0S@2Q2J!ut/X!ut/[Q@2!ut-7m!ut9af;O6Q7`!#4W&7!1M@%!sk%Z!u]65!#Mf8!ut8Y!ut9U!ut9H!ut&!u]-S@3Q2E!u[/>!u[/ZQ@3!u[/Q!u[05YQ6;!'|u$@4g03YAQ5x!-[Y%!'@aFT!'?I;:W!'?10O3S@5O6Q7Hf~!tv%6w!#Ay$!tv%Y!vO6!vf8Y!vf9U!vf9H!vf&!vO+!wf$!v&&9!v&0@4Q!tp%1p+01B!ts&!%cC%!ts%X!t\6!ts8U!ts9H!ts&!t\&!uZ$!tZ%6r!tZ86kp+01E!tZ&J!#?i$!tZ%W!tC6!tZ8H!tZ&!tC$!u$$!tA&]!tA9Sp+01H!tA%5w!#='$!tA%V!t&6!tA%b!$Vi$!t$'E!t$8!%Fz$UQ1HO2p+01KO6Q5q!zN1I!-e]21HO2S@6Q5<O3S@!-e|31UO2S@8Q5>O3S@9!sE4YO2S@:Q5@O3S@;!sE4[O2S@<Q5BO3S@=!sE4^O2S@>Q5DO3S@?!sE4aO2S@@Q5GO3S@A!sE4cO2S@BQ1eO3S@C!sE4fO2S@DQ1iO3S@E!sE4lO2S@FQ1oO3S@G!sE4rO2S@HQ1uO3S@!vT5wO2S@JQ1zO3S@K!sE4{O2S@LQ1|O3S@M!sE4}O2S@NQ1~O3S@O!sB021O2S@PQ23O3S@QO2S@RO2S@SO2S@TO2S@!wX$VO2S@WO2S@XO2S@!wM$ZO2S@!w8$\O2S@]O2Q5PQ5IQ@7Q@!%<d&5<!t:$@Q1<f0Q68!$gm+b!sE%O2Q@6!#@l%T!zO4aQ5!$T085D!#7:75!&X085@!~385!'te85!$2985:!tA9!$&y85!#vw85!#lI85!$Wj6^Q4!$K=6[Q4|!tA84!#Nw6UQ4!&^v84!&n{84!$'86JQ4!#D|84!#dh84m!u-9k!u-9!$Xn84!$M-84!#N?84c!u-9a!u-9!#|J84]!u-9Z!u-9!#nE84!#CW84QO!#zBX!s$1S@^!zb%!#WA25!%#&$6O6!}:$9Q@!+$n&5>!tQ$!}:&5<!}:3>O2Q@8!}:+@^!|&%!t/4>!t/0;Q@[!t/'@!t/0>!t/3@O2Q@:!t/0YQ5@!t/4@!t/0=Q@Z!t/'B!t/0@!t/3BO2Q@<!t/0[Q5B!t/4B!t/0?Q@Y!t/'D!t/0B!t/3DO2Q@>!t/0^Q5D!t/4D!t/0AQ@X!t/'G!t//6A!t/3GO2Q@@!t/0aQ5G!t/4G!t/0CQ@W!$k9-1T!#:E%_!t</1e!$x['@`!sU'eQ@!,8[$<Q1eO2Q@_fqO6Q@B!#>[%!tR%c!#>B&5IQ@EQ@V!t<3fO2S@a!t<0i!t<,b!sU'iQ!%K:$!s2$O2Q@afmO6Q@D!t<0f!t</GQ@U!t<3lO2S@c!t<0o!t<,d!sU'oQ@d!t<'oO2Q@cfiO6Q@F!t<0l!t</IQ@T!t<3rO2S@e!t<0u!t<,f!sU'uQ@f!t<'uO2Q@efeO6Q@H!t<0r!t</KQ@S!t<3wO2S@g!t<0z!t<,h!sU'zQ@h!t<'zO2Q@gfaO6Q@J!t<0w!t</MQ@R!t<3{O2S@i!t<0|!t<,j!sU'|Q@j!t<'|O2Q@if]O6Q@L!t<0{!t</OQ@Q!t<3}O2S@k!t<0~!t<,l!sU'~Q@l!t<'~O2Q@kfYO6Q@N!t<0}!#En'!t30!#@X$m!t3/23!t3,!+[R&23Q@n!t3&23O2Q@mfUO6Q@P!t3/21!t3&O4!s$;Q5IQ5NQ5O!t#&5M!tI/4K!~@3MO2Q5!vV02!#L%&g03ZHS@o!/,[+E!~]&!s:/C!#3z%!s:/A!#5?%!s:/?!#6\%!s:/=!#7y%!s:/;!#9>%!s:/9!#@w$!s:07!#@t$!s:05!#@q$!s:0!#JQ$4!s:00!#@k$!s:/!/7?$4~!s:0{!#@e$!s:0y!#@b$!s:0w!#@_$!s:0t!#@\$!s:0r!#@Y$!s:0p!#@V$!s:0n!#@S$!s:0l!#@P$!s:0j!#@M$!s:0h!#@J$!s:0f!#@G$!s:0d!#@D$!s:0b!#@A$!s:0`!#@>$!s:0^!#@;$!s:0[!#@8$!s:0X!#@5$!s:0U!#@2$!s:0R!#@/$!s:-!s?%1HQ4Qg03[T!s>'O2g03\aS@pQ1HQ2aQ:HO3S@qO7Q@pQ1U!s9,r!s9&Y!s9,s!s9&[!s9,t!s9&^!s9,u!s9%2E!s9,v!s9&J!s9,w!s9&L!s9,xO7Q!tX%!tJ$!t<$!t-$!sx$!sj$!s\$!sNA!s?UpQ1a!tT'O7!~c%QeO4O4i2>3R26!~P$>i2?3R25!s3$?f1f0O2n211100001012!%3n%!sF$4i2@3R24!s3$@!sSEA2R!+_9$A!sR'0!sR<B3R27!s3$B!sSEC3R3!s3%C!sSED3R!'xy%D!sSEE3R1!#5b$E!sSEF3R2!sS%F!sSEG3R2!/5Z$G!sSEH3R28!s3$H!sSEI2R!uV%I!wYEJ2R!s~%J!sREK3R3!x-%K!sSEL3R2!sS%L!sSEM3R2!s3%M!sSEN3R1!uV%N!sSEO3R1!uW%O!vWEP3R1!u&%P!sSEQ3R1!|5%Q!tUER3R1!|o%R!sSES3R1!{a%S!sSET2R!t#%T!sREU3R1!}c%U!sS=i2V2HB!sL$Vi2W1a!s1$Wi2X2y!sc%Xi2Y2y!{O%Yi2Z2y!{-%Zi2[2y!v_%[i2\2y!tH%\i2]4regs!s4$]o").
Qed.

  Lemma ubbody : forall regs (x0 x1 x2 x3 x4 a cnt : Z),
    UBH regs x0 x1 x2 x3 x4 a -> getr regs 7 = Z_to_bv 64 cnt -> lrng (x0, x1, x2, x3, x4) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x300)) : word) m rom)
      /\ UBH r (mlane x0 (WD a)) (mlane x1 (WD (a + 4))) (mlane x2 (WD (a + 8))) (mlane x3 (WD (a + 12))) (mlane x4 (WD (a + 16))) (a + 20)
      /\ getr r 7 = Z_to_bv 64 (cnt - 1)
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a cnt HB R7 HL Ha Ha20.
    pose proof HL as HL'. cbn [lrng] in HL'. destruct HL' as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (ub1 regs x0 x1 x2 x3 x4 a cnt HB R7 HL Ha Ha20) as (r1 & M1 & HB1 & S7 & K1).
    destruct (ub2 r1 _ _ _ _ _ a HB1
                (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4)) as (r2 & M2 & HB2 & T7 & K2).
    destruct (ub3 r2 _ _ _ _ _ a HB2) as (r3 & M3 & HB3 & U7 & K3).
    exists r3. split; [|split; [|split]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite !mlane_Y. exact HB3.
    - rewrite U7, T7. exact S7.
    - solve_kb.
  Qed.

  (** the loop: t2 = k more iterations *)
  Lemma ubloop : forall (k : nat) regs (x : lanes) (a : Z),
    (let '(x0, x1, x2, x3, x4) := x in UBH regs x0 x1 x2 x3 x4 a) -> lrng x ->
    getr regs 7 = Z_to_bv 64 (Z.of_nat k) -> (1 <= k)%nat ->
    adr0 <= a -> a + 20 * Z.of_nat k <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x304)) : word) m rom)
      /\ (let '(x0, x1, x2, x3, x4) := mrun BA k a x in UBH r x0 x1 x2 x3 x4 (a + 20 * Z.of_nat k))
      /\ lkeeps UKBB regs r.
  Proof.
    induction k as [|k IH]; intros regs x a HB HL R7 Hk Ha Hak; [lia|].
    destruct x as [[[[x0 x1] x2] x3] x4].
    destruct (ubbody regs x0 x1 x2 x3 x4 a (Z.of_nat (S k)) HB R7 HL Ha ltac:(lia)) as (r1 & M1 & HB1 & S7 & K1).
    destruct (Nat.eq_dec k 0) as [-> | Hk'].
    - eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_crc32_z_x300 D_crc32_z_x300 ltac:(zcond).
        apply mst_refl.
      + cbn [mrun mstep]. replace (a + 20 * Z.of_nat 1) with (a + 20) by lia. exact HB1.
      + exact K1.
    - destruct (IH r1 (mstep BA a (x0, x1, x2, x3, x4)) (a + 20)) as (r2 & M2 & HB2 & K2).
      + cbn [mstep]. exact HB1.
      + apply mstep_rng.
      + rewrite S7. zbv.
      + lia.
      + lia.
      + lia.
      + exists r2. split; [|split].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_crc32_z_x300 D_crc32_z_x300 ltac:(zcond).
          exact M2.
        * cbn [mrun]. replace (a + 20 * Z.of_nat (S k)) with (a + 20 + 20 * Z.of_nat k) by lia. exact HB2.
        * solve_kb.
  Qed.
End CRCB.
End FXG.
