(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv3a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave after the check's call (the twin of           's lv_T2):
   - ia_lv3c: crc32's return (+0x4d6c) jumps to adler32's (+0x4d78);
   - ia_lv3: from +0x4d78, the result v (a0): check's shadow checked (s3, kept across the call), a0 := frame 432,
     t2 := frame 424, t5 := s10 (left), state->check := v (frame 416), adler's shadow checked, s10 := out (frame 376),
     strm->adler := v (frame 360 = ZP + 96), to +0x4dbc. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(*     (         ,          's InflA_En2a method): symexF's access goals first by the rng fact of the address's own
   base, lia over that fact alone (the engine's path tries every rng fact with lia over the whole context). A shadow_of
   address is rewritten to P / 2 ^ 3 + c first (IbFp6a's form). When nothing fits, symexF_acc's own path runs as before. *)
Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

Definition lv3A_C : cfg := CFG [] [] [] [lv2_RA] [].
Definition lv3K_C : cfg := CFG [] [] [] [lv2_K] [].

(** the check and adler stores *)
Definition lv_memK (M : word -> option byte) (ZP S v : Z) : word -> option byte :=
  wbytes (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 v)) (zw (ZP + 96)) (Z_to_le_bytes 8 v).

Lemma ia_lv3c : forall (R : bvmap 5 word) (M : word -> option byte) (RNG : footprint),
  exists R', mstepsF s6a_segs RNG (mkst R (zw lv2_RC) M s6a_rom) (mkst R' (zw lv2_RA) M s6a_rom)
    /\ (forall q, getr R' q = getr R q).
Proof.
  intros R M RNG. unfold lv2_RC, lv2_RA. symex_pc_lit.
  symF_open s6a_segs lv3A_C 4%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflate + 0x4cc8))) M s6a_rom) R' HR Hfr Hms.
  6: symF_ob_acc.
  5: symF_ob_sok.
  4: symF_ob_fb.
  3: symF_ob_vb.
  2: symF_ob_pins.
  1: symF_ob_sc.
  all: let n := numgoals in idtac "NG-LV3A-1" n.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV3C" G end.
  exists R'. split; [unfold lv2_RA; symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV3C" T end;
                     fail]|].
  intros q. apply Hfr. reflexivity.
Qed.

Section Lv3.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S FK left out v : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw v.
  Hypothesis H19 : getr R 19 = zw (shadow_of (S + 40)).
  (* zlib 1.4 (                 ): left was saved in s6 (x22) across the call (InflA_Lv2a) *)
  Hypothesis H26 : getr R 22 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hfk : 0 <= FK < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Ho : 0 <= out < 2 ^ 31.
  Hypothesis Hv : 0 <= v < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C360 : cell s6a_segs M (FA + 344) 8 (ZP + 96).
  (* zlib 1.4: the return path reloads t5 (frame 448); out and bits' shadow pointer are not reloaded here *)
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ia_lv3 :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv2_RA) M s6a_rom) (mkst R' (zw lv2_K) (lv_memK M ZP S v) s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8) /\ getr R' 29 = zw left
      /\ getr R' 11 = zw v /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 29; 30]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H10 H19 H26 HFA HZP HS Hfk Hl Ho Hv DZF DSF DZS AmF AmZ AmS ZZ ZS C432 C424 C416 C360 C456
              WZ WS Rf Rz Rs Rzsh Rsh.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 40) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh32.
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 96) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh96.
    pose proof (shadow_of_range (S + 40) ltac:(lia)) as R32. pose proof (shadow_of_range (ZP + 96) ltac:(lia)) as R96.
    pose proof (shadow_of_range (S + 104) ltac:(lia)) as R88.
    unfold SHB in R32, R96, R88, H25.
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 96) AmZ AmS ltac:(lia)) as A96S.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DZF; hide DSF; hide DZS; hide A96S.
    unfold lv_memK, lv2_RA, lv2_K. symex_pc_lit.
    (* 1.4: s3's shadow address in the division form the shadow reads use; the bounds of the two shadow addresses
       in that form (the frame-448 reload of t5) *)
    assert (H19' : getr R 19 = zw ((S + 40) / 2 ^ 3 + 2147450880)) by (rewrite H19, shadow_of_div; reflexivity).
    clear H19.
    pose proof (shadow_of_range (S + 40) ltac:(lia)) as R32d. rewrite shadow_of_div in R32d. unfold SHB in R32d.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8d. rewrite shadow_of_div in R8d. unfold SHB in R8d.
    symF_open s6a_segs lv3K_C 30%nat [true; true]
      [RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 40%nat); RVal (EVar 38%nat);
       RVal (EVar 39%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 34%nat); (22, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^31); (36%nat, 2^63); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^48); (40%nat, 2^60)]
      NoRegions [FA; v; (S + 40) / 2 ^ 3 + 2147450880; left; FK; S + 8; S + 40; ZP + 96; (S + 8) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4cd4))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV3A-2" n.
    all: try sh_rd.
    all: try sh_sep.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV3" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV3" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (30%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv3.
End FXG.
