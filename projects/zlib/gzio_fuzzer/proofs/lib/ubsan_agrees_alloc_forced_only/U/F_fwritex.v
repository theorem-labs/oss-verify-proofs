(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/F_fwritex.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 6 of its 110 lines of code are new or changed and 23 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import SFModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Printf_lib F_memcpy.

Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.

Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call usegs m mm MU WM end end.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fwritex_r2 () := "C47Corelib7Classes9Morphisms6ProperC47Corelib7Program6Basics4flipC47Corelib7Classes9MorphismsKrespectful_per_obligation_1I47Corelib4Init9Datatypes4list00K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00C56Stdlib6ZArith6BinInt1Z3addK47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3powK47Corelib4Init9Datatypes6option02C56Stdlib6ZArith6BinInt1Z2leI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z:pow_nonnegC56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init5Logic2eq01K47Corelib4Init9Datatypes4list01K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00I46Stdlib9micromega=RingMicromega7Formula00K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega7EnvRing5PExpr02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromega=ZTautoCheckerI47Corelib4Init5Logic2eq00C46Stdlib9micromega6VarMap4findC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init9Datatypes3nat02K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega:ZMicromega;ZArithProof02K47Corelib4Init9Datatypes4list02K46Stdlib9micromega6VarMap1t03K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega7EnvRing5PExpr07K47Corelib4Init5Logic3and01K46Stdlib9micromega6VarMap1t01K46Stdlib9micromega=RingMicromega7Formula01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem2waC4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics5wviewC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z;lt_ge_casesI47Corelib4Init5Logic2or00K46Stdlib9micromega7EnvRing5PExpr04C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem5wr_atC47Corelib4Init5Logic3iffC47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega5Tauto8GFormula08K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula03K47Corelib7Numbers7BinNums1Z01C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01I47Corelib7Numbers7BinNums1Z00K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205I4ELinuxProcessSemantics?LinuxProcessSem<MemImageType7Segment00K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic4True00I47Corelib4Init9Datatypes:comparison00I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega3Op201C47Corelib4Init9Datatypes3appC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem8bytes_atC47Corelib7Classes9MorphismsIreflexive_reflexive_proxyC47Corelib7Classes>Morphisms_Prop@and_iff_morphismC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC47Corelib7Classes9Morphisms?eq_proper_proxyC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells<cells_wf_appC47Corelib4Init3Nat3addC47Corelib7Classes9Morphisms:respectfulC56Stdlib6ZArith4Znat5Nat2Z9is_nonnegc99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U9F_fwritex9wr_at_appC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem<bytes_at_appC47Corelib4Init9Datatypes6lengthC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5CellsBcells_bytes_lengthC47Corelib4Init5Logic8eq_ind_rC56Stdlib6ZArith4Znat5Nat2Z7inj_addC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells>cells_size_appC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells?cells_bytes_appC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib4Step8rw_cellsC47Corelib7Classes9MorphismsFreflexive_proper_proxyC47Corelib7Classes9MorphismsMtrans_co_eq_inv_impl_morphismC47Corelib7Classes9MorphismsNReflexive_partial_app_morphismC47Corelib7Classes?RelationClasses>iff_TransitiveI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib5Cells4cell00C47Corelib7Classes?RelationClasses=iff_ReflexiveI47Corelib4Init9Datatypes3nat00C45stdpp9bitvector;definitions;bv_unsignedC56Stdlib6ZArith6BinInt1Z6moduloC45stdpp9bitvector;definitions8bv_swrapC45stdpp9bitvector;definitionsDbv_unsigned_in_rangeC45stdpp9bitvector;definitions:bv_modulusC56Stdlib6ZArith6BinInt1Z7div_modC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extC56Stdlib6ZArith6BinInt1Z4of_NC46Stdlib9micromega;ZifyClasses6eq_iffC47Corelib4Init5Logic8iff_reflC46Stdlib9micromega;ZifyClasses3injC46Stdlib9micromega;ZifyClasses5mkrelC46Stdlib9micromega;ZifyClasses9and_morphC46Stdlib9micromega;ZifyClasses7rew_iffK47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega7EnvRing3Pol01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega=RingMicromega5Psatz07K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega7EnvRing3Pol03K46Stdlib9micromega7EnvRing3Pol02K46Stdlib9micromega:ZMicromega;ZArithProof04K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega7EnvRing5PExpr05C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1U:Printf_lib:swrap32_eqC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib6MStateAunsigned_lit_wrapC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3Lib3Mem4sx32C46Stdlib9micromega;ZifyClasses5mkappC46Stdlib9micromega;ZifyClasses6mkapp2K46Stdlib9micromega5Tauto8GFormula07I47Corelib7Numbers7BinNums1N00C46Stdlib9micromega8ZifyInst7Inj_Z_ZI47Corelib4Init5Logic5False00".

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Module DJ.
  Import Ltac2.
  Ltac2 prune_reld () : unit :=
    let bad := SF2.bad_heads () in
    let gv := SF2.vars_of [] (Control.goal ()) in
    SF2.prune_with (fun ty => if SF2.plain_arith false ty then SF2.clean bad ty else SF2.meets (SF2.vars_of [] ty) gv).
  Ltac2 prune_reld1 () : unit := Control.enter prune_reld.
End DJ.
Local Ltac dj_prune := ltac2:(DJ.prune_reld1 ()).
Local Ltac dj_one := first [ Zify.zify; xlia zchecker | sf_unhide; dj_prune; Zify.zify; xlia zchecker | tlia ].
Local Ltac tslia ::= first [ exact I | repeat lazymatch goal with |- _ /\ _ => split end; first [ exact I | dj_one ] ].
Open Scope bv_scope.

Definition fwritex_entry := 0x29d14%Z.

Definition FILE_cells (fl0 : byte) (j1 : list byte) (WEND WPOS : Z) (j2 : list byte) (lbfw : word) : list cell :=
  [CB 1 [fl0]; CB 31 j1; C8 (Z_to_bv 64 WEND); C8 (Z_to_bv 64 WPOS); CB 96 j2; C4 lbfw].

Definition wfile (m : word -> option byte) (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word)
    (B : Z) (content junk : list byte) : Prop :=
  rw_cells usegs m Fp (FILE_cells fl0 j1 (B + Z.of_nat (length content) + Z.of_nat (length junk))
                                          (B + Z.of_nat (length content)) j2 lbfw)
  /\ rw_cells usegs m B [CB (length content) content; CB (length junk) junk]
  /\ Z.land (bv_unsigned fl0) 32 = 0%Z
  /\ (2147483648 <= bv_unsigned lbfw mod 4294967296)%Z
  /\ (0 < B)%Z /\ (B + Z.of_nat (length content) + Z.of_nat (length junk) < 2^64)%Z
  /\ (Fp + 148 <= B \/ B + Z.of_nat (length content) + Z.of_nat (length junk) <= Fp)%Z.

Definition fwritex_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte)
    (S : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp);
              (B + Z.of_nat (length content), B + Z.of_nat (length content) + Z.of_nat (length bs));
              (Fp + 40, Fp + 48)]%Z m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' (bv_unsigned sp - 64) (bv_unsigned sp)
    /\ wfile m' Fp fl0 j1 j2 lbfw B (content ++ bs) (skipn (length bs) junk)
    /\ bytes_at usegs m' S bs.

Lemma wr_at_app : forall segs m a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
  wr_at segs m a (n1 + n2) <-> wr_at segs m a n1 /\ wr_at segs m (a + n1) n2.
Proof.
ltac2:(KReplay.run1 (kr_t_F_fwritex_r2 ()) [] "h01ih16__sat4h24__x1h34__x2h44__x3h57__arithh66__sat3h74__ffh88__varmaph95__with:1Hh;2H0h<2Hah=4__p1h>2Hih?2Hbh@1zhA2H1hB2H2hC2HAhD2HBhE3Ha'hF3Hb'hG1ahH1mhI2n1hJ2n2hK1ohL4segsp%0p;1p;2p;3p;4p;6p;7p;8p-1R0p10000p4p710p9P0p1000SR1p4p710p9P0P1p4p7210p9P0P1p4p73110p9P0p10011p4p710p9g001ij1[Tg002Ij1BTg002nj1]Tg003Lj1PTg003oj1uTg004Qj20Tg004nj1RTg005Lj2fTg005ij1OTg006Kj24Tg006gR0j25Tg007Bj2nTg007jj2:Tg008Fj3kTg008jj2jTg009Kj2UTg009ej1gTg00:Ej2KTg00:cj1eTg00;Aj1dTg00;lj2QTg00<Oj2JTg00=2j2cTg00=Tj2bTg00>@j3=Tg00>Zj3aTg00?9j4`Tg00?kj1HTg00@Jj2ETg00A3j3MTg00A\j2_Tg00BHj3^Tg00Bhj4\Tg00CFj1tTg00Ckj3sTg00DNj4<Tg00Dij1qTg00EGj4FTg00F2j1ITg00GDj3DTg00HAj6XTg00H]j2pTg00IBS00j2mTg00I\j3VTg00J?j2GTg00J\j4NTg00L1j2lTg00LJj1LTg00Lcj7YTg00MGj8oTg00Mkj3iTg00NNj7hTg00O2j6rTg00OVR1f0R2'4p=3f2R3f1R4'0/42p=81:42,53p=1f5R5f4R6f3R71034#I3D;=2#Lp=21542,53p=91073/44/52p=71414/52p=>%I49D73==62#Lp=TP3g00P4R8g00PSR9P9g00Q3R:g00QSR;P4g00R1P2CFg00RXR<FYp=;P7P8P9P9P:P3P4P2Gop=6Ai;42p=AP;P4g00S8P2CFp=CP4P8P9P9P:P2P<FYp=?P3P8P9P9P:P4P2Fhp=@A=342#Lp=Z1434/52p=SP4P8P9P9P:P2Erp=Wg00S_#[g00T^R8#BR<#B#BR=#B#B#BR>#]R?#P%]=#PR=#uR@[%34RA%36RB1073S01%R<RC%R>R>'fRD586%32RE1067RF712P@f8RGf7RHf6RIP4%O=R=E2RJ[^0;39RK%35RL1056RM/4DA1E25RNP@f9ROPGPHP4P=E2RP[^0;39S02PMP7PDA1E26RQP@POPG10HIRRP4P=E2[^0;C7,>MS03'5[14FDPJ\Q^0;59B%3FPFP3PDA1E27P@PGPH10I5RBP4P=E2[^0;C739S04P5PFPDA1E2MPP[^0;C7RP,5L[P0PLPP%3IRP14BDA1E2IP@f:RLPOPGP4P=E2S05[^0;39%3BPBP6PDP@PLPO10GHRQP4P=E2\N^0;C739P2%3HRNPGPRPDA1E2QP@f<RJf;RSPLP4P=E2S06[^0;C7P0A8OQD10OGRT91E2P@f=RUPJPSP4P=E2[^0;%3LRV10LORW/4DA1E2LP@f>RXPUPJP4P=E2S07[^0;39%3WPWPGPDA1E2OP@PXPU10JSRYP4P=E2[^0;C739P2A8SWDA1E2YP@f@RZf?R[10X4R\P=DTS08[^0;%3UR]10UJR^/4DR_A1E2UR`P@fARaPZP[P4P=E2[^0;Rb'5Rc'5%3^S09A8^SDS0:A1E2JRdP@PaPZ10[X/04ReP=DT[^0;S0;'5S0<'5RfP]Pc1nC>Rc1:1CR]%3>1:1D[Rg[Rh%3CRig00UCRjAkC>4UW<R>%3D\j^<iRiP4g00U_1j1C'UP]eO1R]Pgg00VERj#gRk%[jRl1K;4%e;Rm%d;Rn1Q;1Ro1J;8Rp5;nRq%O9R9PqC61cn:R:P2P3g00W1Rrg00WQRs'U1b23==rsdAa;14C`R1b7b8b9X2;S0=PA\E^2;S0>P2PaPOO2b5b1b6b1P_PbPcPhP>PiP]Pgg00X1Rb#HR_#HRs,E;1E;_1E;b5M;Rb5M;g00XPR_'_=^jkRrPlP;1K;3RtP41K;7C\RuPmPn1J;<R<%t8,J;R8'ARv,ApS0?1Q;C=s;?R?5;nRCP9PnA;no8RwP91Ap<Rx=;n?C6C6P:P1b7b8b9X2;X3;X4;1043Ry,02Rz/4DR{%37R|1037R}/4D[[^2;^3;^4;P2P[PZPaP5PUO5b5b1b6b1P3P4PcPhP>PiP]PgPrPlPuPmPn1Cp<,?nS0@9@nqS0AP9PnPwP91Cpv,?nRv9@nqC6C6P:P1b7b8b9X2;X3;X4;1:24Rw,5E%33R~1076713\|[^2;^3;^4;P2PafBR|P5P6P[O5b5b1b6b1O2X>`X0;C<C<Q09Q0<PcPhP>PiP]PgPrPlP;PtP4%q;C\S0<PmPnPqP9PnA;no<RtP9A;noxRrC6C6P:P1b7b8b9X2;X3;%3}R`\~\E^2;^3;P2PZPaPOPXO4b5b1b6b1Q0:Q0;PcPhP>PiP]PgPkPlPuPmPnPCP91Ax8S0;=;n?R?C6P:P1b7b8b9X2;X3;X4;A8y7D\{^2;^3;^4;P2P[PZPaP5O4b5b1b6b1PcPhP>PiP]PgPkPlPuPmP;Q0?g00Y<S0?Q0;CF,?nP:P1b7b8b9X2;X3;X4;1024R{/03Ry9=;z^2;^3;^4;P2P5P|fCRzO3b5b1b6b110[\==;eP;10[3Re,0Z%I2R\9Dz|=Z@=X@;P7PePcPhP>PiP]Pg%Hs,E;=M;b/__=^jkPlPuPmPn1C<8,?n9@ntP9PnPqP91Ap8Rt,Cx,?n9@nrC6C6P:P1b7b8b9X2;X3;X4;A1A43103691`}\A[^2;^3;^4;P2P|PIPzP5PaO5b5b1b6b1O210Z[R`/03P2EXb;X>dX0;C<C<C<W:W?P4P2O2n2001000000121000000W;W<P4P2O2n2001000000121000000X;KQ04P0Q02Q03A8IMDA1E2BQ05[^0;59PP214RDA1E2HP@PSPLPOP4P=E2[^0;59NP0%3GA1E2GRNQ06[^0;9SQDPTPHPDP@PUPJ10SLRJP4P=E2\N^0;C7,>TA8LTDA1E2WQ07[^0;59V[P2A1E2SP@P[PXPUP4P=E2[^0;9SJDP014YDQ08\d^0;PXP^PD10XURU91E2P@P|PaPZP4P=E2[^0;C7,>X\fP214UDA1E2[RUP@PzP|PaP4P=E2[^0;P`PXPDP@fDRfPz10|aR^P4P=E2\U^0;C7,>`P010aZRa#3PaP[PDA1E2ZP@fERZPf10z|R[P4P=E2[^0;C7P|PaPDA1E2^P@fFR^PZPfP4P=E2[^0;C7,>|P2%3[10fzP|PDA1E2zP@fHR[fGRa10^ZR`P4P=E2[^0;C7P010ZfR0?8zDA1E2fP@fIRfP[10a^RzP4P=E2[^0;P^P0PDA1E2`P@fJR`PfP[P4P=E2[^0;C7,>^P2A8zZDA1E2aP@fLRzfKRZ10`fP4P=E2[^0;%3f10[a=8fDRa10f[91E2REP@fMRfPzPZP4P=E2[^0;R['5PcPhP>PiP]PgQ0=Q0>P2PfP|O2b5b1b6b1PaP[PcPhP>PiP]PgPkPlPuPmPnP?P9PCC6P:P1b7b8b9X2;X3;X4;14yDA84}D[^2;^3;^4;P2PZPzPfP5O4b5b1b6b11p4`1:4`14`4'mQ001:3Z14Z3P@fORZfNR`PfP7P=E2P21:7zPXP6PcPhP>PiP]Pgp-0RXPkPlQ0<PmPnQ0@P9Pn1Wn69@nqP9Q0AC6C6P:P1b7b8b9X2;X3;W=15A7A1~37[\w^2;^3;^=XP2fQRwfP'0,:GPwPGP6PHO5b5b1b6b1O2W:P2O114z7PcPhP>PiP]PgPkPlPuPmP;AV;8<,AxQ0?PtCF,?nP:P1b7b8b9X2;X3;X4;1G34,0{10235=;^2;^3;^4;P2PGPwfRR{O3b5b1b6b110`f1G6f'010`65=;P;10Z`1G5`R`'0AD{w\=Z@=X@;PIP`PcPhP>PiP]PgPkPlPuPmPnA;n<pP9Pn1Wn5=@nvP9AV;p<R<9;no1C<8,?n5@nC6C6P:P1b7b8b9X2;X3;X4;X=X1442A164}1G37R}1:}6'>[[^2;^3;^4;^=XP2%3OPwP{POP5PGO6b5b1b6b1O210Z5P2EXb;W:P2O1n200100000021100011000bKX>EX0;C<C<WDWFP4P2O2n2001000000121000000W:WEP4P2O2n2001000000121000000W:WCW?P4P2O2n2001000000121000000W:X<VP4P2O2n2001000000121000000W:P4P2O2n2001000000121000000W:C<PIP5P6Q01CNPIP5P6P7CNPIP5PFP3CN'5'leXBAWAXJ;XI;XG;WHWLo"). Qed.

Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <-> rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
ltac2:(KReplay.run1 (kr_t_F_fwritex_r2 ()) [] "h01Hh12B2h25lemmah32B1h42R1h52R2h62W1h72W2h87__arithh94__x1h:4cstrh;1nh<1Ah=1Bh>4__ffh?8__varmaph@5__withA3cs1hB3cs2hC1lhD1mhE4segshF1zp%0p;1p;3p;2p;4p;6p;7p;8p;5p;9p;;g001ij1ETg002Ij1>Tg002nj1NTg003Lj1KTg003oj1pTg00Ycj3CTg00Z@j14Tg006gR0j20Tg00L1R1j2<Tg00[Zj12Tg00]7j43Tg00J\j41Tg00^Oj3oTg00_ER2j6ITg004Qj25Tg00`7j1@Tg00aSj1:Tg00b3j2^Tg00b_j2]Tg00d=j2\Tg00dTj4[Tg00e;j1LTg006Kj2BTg009ej1ZTg00:Ej2YTg00:cj1XTg00;Aj1WTg00;lj2VTg00<Oj2UTg00EGj4TTg00Lcj7QTg005ij1PTg00MGj8RTg00=2j2STg009Kj2nTg00=Tj2mTg00>@j3lTg00>Zj3iTg00?9j4hTg00e`j7fTg00g=j5eTg00hYj2GTg00i9j2cTg00HAj6bTg00DNj47Tg00j]j6DTg00k;j2aTg00k^j2`Tg00m>j2gTg00n_j4JTg0108j4_Tg010kl9jTg011el;kTf0R3#@#:p=6p-0R4P1f1R5P3C_p=Af2R6/05/03p=?f5R7f4R8f3R9P6P5C3'0/03p=8P4P1g012`P7P8P9P6P5P3M9jp=FP4f6R:P1P7P0P2P8P9P6P5P3M;kp=MP7P81G65#:,59P3C3,0:p=91096/05/03p=;1G53#:p=HP8P91565P3C3p==%:3,55p=dP9P6P5P3C3,08p=Og00S_#Eg00T^R2#>#>#>R;#>#>#>#N#K%N;#KR;#p[g00QSR<g013QR=#ES00Q00AC=53R>#4%45R?%43R@'0RA'<AC=65R=#4RBP7P8P9%2=C3RC'0RDP7P8P9%6=C1R='0%46RE/0?RF/0CRG/0=PDPGPBPFP3PCPCg014i9o41RB/ACEIP=P=1AB=EIP7P8P9%26RCC3RGP7P8P9%66RDC1RH5?ES01P?P7P8159DRI%25RJP7P8PI%@5RI#:RKC1RLE8S02'0RMPM1^4MRNEFW21]53%E;RO%23RP9C;JRQPFP7P8P9P3P=E8/<MXCOg015YRO%@3R=,\IS03P7P8P9AC;CJC3RR,0FRSP7P8P9%:3RTC1'0/<MX;OP<%:=RU,5KRVP7P8P9P3C1,0S/<MXF<P8P9P6PVC1P8P9P6PKC1RVP8P9156KS04PUC1RW'0RX'<P7P8P915DKC1RY,0S10HLRL,0SRHP4^=4RZP4P4P1P1C[R1PS1ABSPYPLP3FMPMPMPNEFW2P8P9P6PKPU%LIg00OVRY/BKg00VERK#Z%EK1Y<5%X<%W<RKg00P4R4g00PSR[P[g00Q3R\PKP4P[P[P\P<1V<Yg00R11U<2CTg00RXFQR2%P[P2GR1SK\P3P6g00W1R\g00WQRK'n1m36=l\KdAi<Y5Chb>b?b@X9<RK1BY31BY5[^9<R<P3%69R\P5O2b8b:%L=1BYUPKP<P3PDP5O2b8b:FfP8P9P6PQC3P8P9P6PJC3RQP8P9P6P;PJPPF9R<'<PHPGP7P8P9P;PCPJF9RG,0FRH/0LRKPSPHPZP1PF1ABFPRPGP3FMPLPL1ABLEIPMPMPNEFW2P8P9P6PJPPDeA?A<XR<PM[P?PQPVP@P8P9Q04PPPWE8C;S05PK[P0PHPL%49RLP:P7P8%29RHC3S06P:P7P8P\C1RKPEP:P7158\R\PCP:P7P\PDC1RDE8C;P3%48R\f7RWP:P7%28RPC3R@PWP:P7P;PPPHF97?LP0%47RV/0\f8RQPWP:%27R?C3RMPQPWP:P;P?PPF9f9RPPQPW%6:RXC1PPPQ15WXS07%67S08C1S09'0%4WRAf:RJPPPQ%2WS0:C3S0;'0S0<PJPPPQ%6WRNC1RB%4:RGPJPP15QNRN%2:S0=PJPPPNPXC1RXE83?[P310AGRGP0%4QS0>PAf<RAf;RNPJ%2PRRC3PAPNPJP;PR%2QS0?F9f=RFPAPN%6JR1C1PFPA15N1S0@%6PS0AC1S0B'0%4NS0Cf>RZPFPA%2NRSC3RYPZPFPA%6NRUC1R2%4JR[PZPF15AURU%2JS0DPZPFPUP1C1R1E8C;[[P3f?RUPZPF%2AR4C3PUPZPFP;P4PSF9P0f@R]PUPZ%2FR^C3P]PUPZ1H;^P4D=fAR_P]PU%6ZR`C1P_P]15U`S0E%6FRaC1S0F'0%4URbfBRcP_P]%2URdC3RePcP_P]%6URfC1Rg%4ZS0GPcP_15]fRf%2ZS0HPcP_PfP`C1R`E8C;[P3fCRfPcP_%2]S0I,H;PdD=fDRhPfPc%6_RiC1PhPf15ciS0J%6]RjC1'0P0fERkPhPf%6cRlC1PkPh15flPiC1Ri%4fS0KfFRmPkPh%2fRnC3S0LPmPkPh%6fRoC1Rp%4cRqPmPk15hoRo%2cS0MPmPkPoPlC1RlE8C;P3fGRoPmPk%6hRrC1fHRsPo%@k,dmPrC1RtPO%2mRu,G;RvfJRwfIRxPsPTPuD=X;OS0NP7%@mRT1cmNS0OEbPxPsPo%:TS0P%2kS0QD=%4oRyPwPxPs%2oRzC3R{'0S0RPwPxPs%6oR|C1R}'0%4mR~PwPx15s|R|PuC3S0S'0S0TPwPxP|Q0PC1R|'0Q0RP}PyP{PAPWC7P6C7Q0TP|P~Q0SPNP3C7P5C7C7b1W5W4P5P3O2n2001000000120000000W0W1X3eP5P3O2n2001000000121000000W0X7[X6[P5P3O2n2001000000121000000W0P5P3O2n2001000000121000000W0P5P3O2n2001000000121000000X0<Q05P0Q01Q02PLPEQ06P:P7P8P;PHPCF910KDC;P3PWP:P7%68C19?\@P010VMPQPWP:Q08C1PVPPPQQ07P?Q09E8Q0;PJPPPQP;Q0:Q0=F910BX5?G[P3Q0<P0Q0>PNPJPPQ0?C3PAPNPJQ0AC1%4PPFPAQ0@PRQ0BE8Q0CP[PYPZPFPAP;PSQ0DF91021C;[[P3PUPZPF%6AR1C1%4AP]PU15ZaRaP4P]PUPaP1C1E8P0%4FP_P]Q0EP^DOQ0FPbQ0GPePcP_P]P;PdQ0HF910g`C;P3PbPfPc15_jPdDOP0%4]PhPfQ0JQ0IC3Q0KPqQ0LPmPkPhP;PnQ0MF910plC;\iP3PoPmPkPrPnD=POPTQ0NP5PvQ0OEDPxPsPo%:vQ0QD=10y~RvPwPxPs1H;zPuD=Ru,0{Rz'010}|PvPzPyP~PAP9C7P{PuPNP3C7C7P}P|PJP5C7C7b1X5tW1X7qP5P3O2n2001000000121000000W0P5P3O2n2001000000121000000W0W4X3YX6[P5P3O2n2001000000121000000W0P5P3O2n2001000000121000000W0P5P3O2n2001000000121000000W0C7O2O2Q03#:1aI=ED%@>1`53ED%2>1g53EDO2P8P9P6P>CJP8P9P6P5CJP8P9Q04P3CJ'0'<eWBWAW<WDWEo"). Qed.

Lemma sx32_neg : forall w : word, (2147483648 <= bv_unsigned w mod 4294967296)%Z ->
  (9223372036854775808 <= bv_unsigned (sx32 w))%Z.
Proof.
ltac2:(KReplay.run1 (kr_t_F_fwritex_r2 ()) [] "h01xh12H1h23H11h32H6h42Hah54__p1h64__p2h77__sat16h84__x1h94__x2h:4__x3h;4__x4h<4__x5h=4__x6h>4__x7h?1zh@1HhA2H0hB3H10hC3H12hD3H13hE3H14hF2H2hG2H3hH2H4hI2H5hJ2H7hK2H8hL2H9hM1RhN2R0hO7__arithhP4__ffhQ7__sat15hR8__varmaphS5__withT1mhU1nhV1qhW2q0hX2q1hY1rhZ2r0h[2r1h\1wh]1yp&0p;1p;2p;3p;4p;<p;6p;Bp;7p;8g002Ij10Tg002nj1gTg003Lj1wTg004nj1ATg0168j22Tg016bj21Tg006Kj2>Tg017Bj2{Tg005LR0j2UTg004Qj2<Tg017ik20DTg018\k10:Tg019Ej2\Tg00LJj1hTg019fj2@Tg01:Cj2FTg01:`j2XTg007jR1j23Tg01;Gj2VTg006gj2GTg01;nj2[Tg01<Tj2bTg008jj2aTg009Kj2:Tg01=:R2j1dTg00>@j3NTg01=Xj3qTg01>>j1pTg01>\j4oTg01??m<0FTg01?dk60ETg01@Mk40CTg007Bk20@Tg008Fk30>Tg01A4j1_Tg01ARj2JTg00?kj14Tg01B3j3^Tg00@Jj2lTg00CFj1BTg01B\j2RTg01CEj3TTg01Cnk409Tg01DOk308Tg00A\j2jTg01E0k306Tg01E\j2STg009ek105Tg00BHk302Tg001ik101Tg00:Ej2MTg00Bhj4ZTg00:ck100Tg00;Aj1~Tg00;lj2HTg00EGj4PTg005ij1}Tg01FHj3WTg00Mkj3OTg00<Oj2cTg00I\j3|Tg00=2j2zTg00=Tk203Tg00>Zk304Tg00?9j4yTg00J?j2iTg01Fkk107Tg00j]j6kTg01HJj2xTg01I0k10;Tg01JTj1uTg01Khm<0<Tg01LMmB0=Tg00A3j3`Tg00O2j6tTg00Lck70?Tg00NNj7sTg01M3k60ATg00MGk80BTf0R3#0#0p=m%03#0#0#0#0#0#0#0p=8%03#0#0#0p=rf2R4f1R5'1/i3p=Cg00OVR6/>3p=61353,G4p=91245/<3p=5g00QSR7?N36p=LAN753p=?1<45/13p=vg01MWR8P7P7P7P2P2f5R2f4R9f3R:P4P5P3N<0<p=nP7P7P7P7P7P7P0P3P5P4P0P:P9P2f6R0f7R;f8R<f9R=NB0=p>0G1l73p=;A`753p=]A`7539`74p=K%B3#B#B#Bp=DP5g00P4R>g00PSR?P?g00Q3R@P3Etp=f1c73p=EP5P>P?P?P@P3g00RXK0?p=7P4P>P?P?P@P5P3Fsp=YP7P5g00Y<P3CPp=IP5P>P?P?P@P3J0Ap=eP:P>P?P?P@P4P5P3L0Bp==P7P5g00R1P3CPp=Qg00T^R>#0RA#0RB#0#mRC#0RD#gRE#w%0D#8#8#8RF#ARG12E3%0FRF#ARH'1'>P7%gC12E5RC'{RI%AARJ%ADRD'URK'1%0F#m#r#8#8#8RL#ARM/>3X?7P71<CG?CHG113K,>MX?720DE5%6C&0:E79CA5E4G?CHG%0L#ARL'\%LLRN#hA5E:G?CHGRO1@OL,FL11OL'<'?[1XOL136LROA5E9G?CHGRP/1LRQ#6?9QL[1VPL13L6A5E2G?CHGRP/1LRQ,3L1>Q6'G[1[PLA5E0G?CHGRP/@L#L\N1bPLA5E;G?CHGRP/1L/?P\N1@PLP7A5E<G?CHG/1LP7A5E=G/\H%LHRP#hRQf:RR=5EGRS1@SH,FH11SH'<'?[1XSH136HRSf;=5EGRT/1HRU#6?9UH[1VTH13H6RTf<RU=5EGRV/1HRW,3H1>W6'G[1[VHf=RV=5EGRW/@H#L\P1bWHf>RW=5EGRX/1H/?X\P1@XHP7f?RX,2E?vGHP7f@RY,2E/\HfA,2ERZ1@ZH,FH11ZH'<'?\Q1XZHfB,2ERZ/1HRQ#6?9QH\S1VZHfC,2ERZ/1HRQ,3H1>Q6'G\T1[ZHfD,2ERZ/@H#L\P1bZHfERZ,2ERT/1H/?T\P1@THP7fFRT,2E/1HP7P2g00U_RQ1a6H':PSeRSO1%63?93HPVPSO1%6<RS?9<HPZ1a6L,:QPOeO1%6Y?9YLfJ,2ERO#6RV%dER[,UJR\,3OR]'GA9VOKR^PVP]PVP3X07R]PDO1R_,UJR`,3Op-0Ra/:VANaVVe9qVVP7P7P1P]P11353#pX]7X07POPO1:7OP\P`P]P]P]P7P7g01N51U53Co,:7XT7XU7PJPJ1:7JP[P_P]P]%d3,:7X08PEPD1:7DEnN:0GN<0FJ0EfHH0CP^20@JD136JR^%6D136K[R8[%6JR]g00UCR_B0>JD5UW4%6K\_^4]P51a6J,:QP^eO1P8g00VER8%_>,J7g00X1R^#4RQ#4#4R]#4R_#4RK#4RD#4R[#;R`5^7%;KRK%;_R_%;QRQ']3K1l7^R^%4[R[#;%_F,J7%;D5^7%B>RD#BRF#B#D#D#D#D#D#D#DR\#A,R7=T7K%_\,J7=^7_']3KP71J7JP>%A>,J7H09:087D%8\#8#8#8#A,R7=T7^1R7H%;]5T7%4[#4#4R[#4R]#4#;%;]3K7KQg00XPRQ'j1R7L=T7^%;[1]`K3K/jQ406,S^'S'S'S&058402&018P7P71M79P41M70CZP5P71M72P:1M7;CZCZ&007%~7R81f8=P7%EAR^g00S8RQ1H7HRKCP,785Y8%}?R?P8P81H76R`,IK,78,e8R[P?%BA#ERA%EF9W7K=O7^'I,78C=P?P8%EDRF,Q`,78P7PFPQPKCP,785Y8P?P8P8P[P?1H7GR[9O7A%0D#E9W7K=O7F'I,78C=P?P81c7>R>,Q`,781f8R5Y8P?P8P81H7LRR/I`,78,e8P?A|7F[%EB9W7R=O7>'I,78C=P?P81Q[^,78P?1H7M/Q>,78C=C=C=C=C=C=C=1z8@P3P4g00W1R8g00WQR@':20334=N8@dB04765CybPbRbSX87X97X:7X;7X<7X=7X>7X5aX6aA9;5Hg01NYR6\PRP1FH</<:,?0[%69R:?99H1<<G1FH=/<0'?\P1G:UP6\N1i<G1FL=/<0'?[1>G;1>M;[[[[[[[^87^97^:7^;7^<7^=7^>7^5a^6aP313TLPSP=PYfO,2EfGPXP<PTP;PWP0PZP2fLfNO@bOb7bQb7bNb1b3b2b[bXbEbDbCb2bBbZbWbLbKbJb3bIbYbVbHbGbFb1bAbMPI&07CEk1xEI,2E&0;IEk%u5,2E,>MeW@W\o"). Qed.

Definition memcpy_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (D : Z) (a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + bv_unsigned a2)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at usegs m' (bv_unsigned a1) src.

Ltac unwrap_in K := rewrite ?land_W64 in K; change (2^64)%Z with 18446744073709551616%Z in K; rewrite ?Z.mod_small in K by lia.

Definition fwritex_postZ (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (Fp : Z) (fl0 : byte) (j1 j2 : list byte) (lbfw : word) (B : Z) (content junk : list byte)
    (S : Z) (bs : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length bs))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(q - 64, q);
              (B + Z.of_nat (length content), B + Z.of_nat (length content) + Z.of_nat (length bs));
              (Fp + 40, Fp + 48)]%Z m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' (q - 64) q
    /\ wfile m' Fp fl0 j1 j2 lbfw B (content ++ bs) (skipn (length bs) junk)
    /\ bytes_at usegs m' S bs.

