(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave, data_type (+0x4dbc .. +0x4e68;             ), the twin
   of J6U/Infl6B's data_type part: bits (frame 392), last (frame 344, a sign-extending lw: la32 is its low 32 bits) and
   mode (t2) read behind their shadow checks, strm->data_type := bits + 64 (last <> 0) + 128 (mode = TYPE) +
   256 (mode = LEN_ or COPY_) (ZP + 88), then wsize's shadow checked (frame 256 = S + 60). *)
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

(* the symbolic run's data_type, the model's (J6U/Infl6B's dtv_exec, with last read as its low 32 bits) *)
Lemma last_nzA : forall la32, 0 <= la32 < 2 ^ 32 -> (0 <? szwrap 32 la32 mod 2 ^ 64) = negb (la32 =? 0).
Proof.
  intros la H. destruct (Z.eqb_spec la 0) as [->|NE]; [reflexivity|]. cbn [negb]. apply Z.ltb_lt.
  unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296 in *.
  change (2 ^ 64) with 18446744073709551616. Z.to_euclidean_division_equations. lia.
Qed.
Lemma lxor_eqbA : forall a k, 0 <= a -> 0 <= k -> (Z.lxor a k <? 1) = (a =? k).
Proof.
  intros a k Ha Hk. assert (X : 0 <= Z.lxor a k) by (apply Z.lxor_nonneg; lia).
  destruct (Z.eqb_spec a k) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor a k <> 0) by (intros E; apply Z.lxor_eq in E; lia). lia.
Qed.
Lemma lor01A : forall b3 b4 : bool, Z.lor (if b3 then 1 else 0) (if b4 then 1 else 0) = (if b3 || b4 then 1 else 0).
Proof. intros [|] [|]; reflexivity. Qed.
Lemma dtv_execA : forall bi la32 mo, 0 <= la32 < 2 ^ 32 -> 0 <= mo ->
  (if 0 <? szwrap 32 la32 mod 2 ^ 64 then 1 else 0) * 2 ^ 6 + bi + (if Z.lxor mo 16191 <? 1 then 1 else 0) * 2 ^ 7
  + Z.lor (if Z.lxor mo 16199 <? 1 then 1 else 0) (if Z.lxor mo 16194 <? 1 then 1 else 0) * 2 ^ 8
  = bi + (if negb (la32 =? 0) then 64 else 0) + (if mo =? TYPE then 128 else 0)
    + (if (mo =? LEN_) || (mo =? COPY_) then 256 else 0).
Proof.
  intros bi la mo Hla Hmo. rewrite last_nzA by exact Hla. rewrite !lxor_eqbA by lia. unfold TYPE, LEN_, COPY_.
  rewrite lor01A. destruct (negb (la =? 0)); destruct (mo =? 16191); destruct ((mo =? 16199) || (mo =? 16194)); lia.
Qed.

(* after data_type and wsize's shadow check, before wsize is read *)
Definition lv4_D : Z := (addr! (AddrA.f_inflate + 0x4dc4)).
Definition lv4D_C : cfg := CFG [] [] [] [lv4_D] [].

Section Lv4.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S bits la32 mode : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H22 : getr R 30 = zw (shadow_of (S + 8)).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  (* zlib 1.4 (                 ): bits' shadow pointer is reloaded from frame 368 here (a1), as the dsl did; 1.3.1's
     a4 = shadow_of (S + 104) premise is gone *)
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis Hla : 0 <= la32 < 2 ^ 32.
  Hypothesis Hm : 0 <= mode < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C384 : cell s6a_segs M (FA + 368) 8 (shadow_of (S + 104)).
  Hypothesis C344 : cell s6a_segs M (FA + 352) 8 (S + 12).
  Hypothesis C392 : cell s6a_segs M (FA + 376) 8 (S + 104).
  Hypothesis C256 : cell s6a_segs M (FA + 248) 8 (S + 72).
  Hypothesis CB : cell s6a_segs M (S + 104) 4 bits.
  Hypothesis CL : cell s6a_segs M (S + 12) 4 la32.
  Hypothesis CM : cell s6a_segs M (S + 8) 4 mode.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ia_lv4_dt :
    exists R' dt, mstepsF s6a_segs RNG (mkst R (zw lv2_K) M s6a_rom)
                    (mkst R' (zw lv4_D) (wbytes M (zw (ZP + 88)) (Z_to_le_bytes 4 dt)) s6a_rom)
      /\ dt = bits + (if negb (la32 =? 0) then 64 else 0) + (if mode =? TYPE then 128 else 0)
              + (if (mode =? LEN_) || (mode =? COPY_) then 256 else 0)
      /\ getr R' 16 = zw (S + 72) /\ getr R' 12 = zw mode
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H25 H22 H7 HFA HZP HS Hb Hla Hm DZF DSF DZS AmF AmZ AmS ZZ ZS C384 C344 C392 C256 CB CL CM
              WZ Rf Rz Rs Rzsh Rsh.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh88.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 12) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh12.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 72) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh60.
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 88) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as ShZ88.
    pose proof (shadow_of_range (S + 104) ltac:(lia)) as R88. pose proof (shadow_of_range (S + 12) ltac:(lia)) as R12.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. pose proof (shadow_of_range (S + 72) ltac:(lia)) as R60.
    pose proof (shadow_of_range (ZP + 88) ltac:(lia)) as RZ88.
    unfold SHB in R88, R12, R8, R60, RZ88, H25.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 72) AmS AmZ ltac:(lia)) as A60Z.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DZF; hide DSF; hide DZS; hide A60Z.
    unfold lv2_K, lv4_D. symex_pc_lit.
    symF_open s6a_segs lv4D_C 60%nat [false; false; false; false; false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (30, EVar 34%nat); (1, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 2^60); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 64); (40%nat, 2^32); (41%nat, 2^31); (42%nat, 2^48)]
      NoRegions [FA; ZP; shadow_of (S + 8); S + 8; shadow_of (S + 104); S + 12; S + 104; bits; la32; mode; S + 72]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4d18))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV4A-1" n.
    (*     (         ): the sweeps one sentence per goal, last first (was sh_rd / sh_sep / side / div: 3.9 s) *)
    8: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    7: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    6: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    5: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    4: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    3: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    2: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    1: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV4" G end.
    symex_pc_lit.
    match type of Hms with
    | mstepsF _ _ _ (mkst _ _ (wbytes _ _ (Z_to_le_bytes 4 ?d)) _) => exists R', d
    | ?T => idtac "HMS-LV4" T; fail
    end.
    split; [exact Hms|].
    split; [exact (dtv_execA bits la32 mode Hla ltac:(lia))|].
    split; [symex_reg HR (16%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv4.
End FXG.
