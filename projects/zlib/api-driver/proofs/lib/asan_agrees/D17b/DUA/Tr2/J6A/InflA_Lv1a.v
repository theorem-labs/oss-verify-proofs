(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave, the first leg (+0x4c04 .. +0x4d04;             ), the
   twin of the start of           's lv_T1, in two walks (one walk over both makes SymEx2F merge the stores):
   - ia_lv1r, RESTORE (+0x4c04 .. +0x4c74), each store behind its shadow check: next_out := put (frame 280 = ZP + 24,
     put from frame 448), avail_out := left (t5), next_in := s5, avail_in := have (s8; frame 288 = ZP + 8),
     state->hold := s10 (frame 272), state->bits := s3 (frame 392);
   - ia_lv1t, the totals (+0x4c74 .. +0x4d04): total_in += (in - have) mod 2^32 (in = frame 352), total_out +=
     out - left (out = frame 376), state->total += out - left (frames 264 = ZP + 40, 304 = S + 40). It stops before
     wrap & 4 is read. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a.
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

(* RESTORE's end, and the totals' end (before wrap & 4 is read) *)
Definition lv1_R : Z := (addr! (AddrA.f_inflate + 0x4bcc)).
Definition lv1_A : Z := (addr! (AddrA.f_inflate + 0x4c5c)).
Definition lv1r_C : cfg := CFG [] [] [] [lv1_R] [].
Definition lv1t_C : cfg := CFG [] [] [] [lv1_A] [].

(** RESTORE's stores, in the order the code makes them *)
Definition lv_memR (M : word -> option byte) (ZP S PUT left nx have hold bits : Z) : word -> option byte :=
  wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
    (zw (ZP + 24)) (Z_to_le_bytes 8 PUT)) (zw (ZP + 32)) (Z_to_le_bytes 4 left)) (zw ZP) (Z_to_le_bytes 8 nx))
    (zw (ZP + 8)) (Z_to_le_bytes 4 have)) (zw (S + 96)) (Z_to_le_bytes 8 hold)) (zw (S + 104)) (Z_to_le_bytes 4 bits).
(** the totals' stores *)
Definition lv_memT (M : word -> option byte) (ZP S tin' tout' tot' : Z) : word -> option byte :=
  wbytes (wbytes (wbytes M (zw (ZP + 16)) (Z_to_le_bytes 8 tin')) (zw (ZP + 40)) (Z_to_le_bytes 8 tout'))
         (zw (S + 48)) (Z_to_le_bytes 8 tot').

Section Lv1r.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S PUT left nx have hold bits : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx < 2 ^ 63.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C280 : cell s6a_segs M (FA + 272) 8 (ZP + 24).
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 PUT.
  Hypothesis C312 : cell s6a_segs M (FA + 304) 8 (shadow_of (ZP + 32)).
  Hypothesis C336 : cell s6a_segs M (FA + 328) 8 (shadow_of ZP).
  Hypothesis C320 : cell s6a_segs M (FA + 312) 8 (shadow_of (ZP + 8)).
  Hypothesis C288 : cell s6a_segs M (FA + 280) 8 (ZP + 8).
  Hypothesis C328 : cell s6a_segs M (FA + 320) 8 (shadow_of (S + 96)).
  Hypothesis C272 : cell s6a_segs M (FA + 264) 8 (S + 96).
  Hypothesis C384 : cell s6a_segs M (FA + 368) 8 (shadow_of (S + 104)).
  Hypothesis C392 : cell s6a_segs M (FA + 376) 8 (S + 104).
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (*     (         ): pre in three sentences (pre. pre_b. pre_c.; was one, over 2 s) *)
  Local Ltac pre :=
    let hide0 H := (let T := type of H in change (lhd T) in H) in hide0 DZF; hide0 DSF; hide0 DZS;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 32) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh32;
    pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh0;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 8) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh8;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 96) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as Sh80;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 104) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as Sh88.
  Local Ltac pre_b :=
    pose proof (shadow_of_range (ZP + 32) ltac:(first [clear - HZP HS; lia | lia])) as R32; pose proof (shadow_of_range ZP ltac:(first [clear - HZP HS; lia | lia])) as R0;
    pose proof (shadow_of_range (ZP + 8) ltac:(first [clear - HZP HS; lia | lia])) as R8; pose proof (shadow_of_range (S + 96) ltac:(first [clear - HZP HS; lia | lia])) as R80;
    pose proof (shadow_of_range (S + 104) ltac:(first [clear - HZP HS; lia | lia])) as R88;
    unfold SHB in R32, R0, R8, R80, R88, H25;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 32) AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A32Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 ZP AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A0Z;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 8) AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A8Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 96) AmS AmZ ltac:(first [clear - HZP HS; lia | lia])) as A80Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 104) AmS AmZ ltac:(first [clear - HZP HS; lia | lia])) as A88Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 104) AmS AmS ltac:(first [clear - HZP HS; lia | lia])) as A88S;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide A32Z; hide A0Z; hide A8Z; hide A80Z; hide A88Z; hide A88S.
  Local Ltac pre_c :=
    unfold lv_memR, lv1_R, pca_leave.

  (** RESTORE *)
  Lemma ia_lv1r :
    exists R', mstepsF s6a_segs RNG (mkst R (zw pca_leave) M s6a_rom)
                  (mkst R' (zw lv1_R) (lv_memR M ZP S PUT left nx have hold bits) s6a_rom)
      (* zlib 1.4 (                 ): RESTORE goes through a1 / a2 only; 1.3.1 kept shadow_of (S + 104) in a4 for
         +0x4df0 (InflA_Lv4a's H14), 1.4 does not *)
      /\ (forall q, reg_in q [11; 12; 14]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H25 H30 H21 H24 H26 H19 HFA HZP HS Hp Hl Hnx Hhv Hh Hb DZF DSF DZS AmF AmZ AmS ZZ ZS
              C280 C448 C312 C336 C320 C288 C328 C272 C384 C392 WZ WS Rf Rz Rs Rzsh Rsh.
    pre. pre_b. pre_c. symex_pc_lit.
    symF_open s6a_segs lv1r_C 40%nat [false; true; false; true; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat); RVal (ELit 0); RVal (EVar 43%nat); RVal (ELit 0); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (ELit 0); RVal (EVar 48%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (29, EVar 34%nat); (26, EVar 35%nat); (27, EVar 36%nat);
       (20, EVar 37%nat); (19, EVar 38%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^63); (36%nat, 2^31); (37%nat, 2^64); (38%nat, 64);
       (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^60); (44%nat, 2^60);
       (45%nat, 2^60); (46%nat, 2^60); (47%nat, 2^60); (48%nat, 2^60)]
      NoRegions [FA; ZP; left; nx; have; hold; bits; ZP + 24; PUT; shadow_of (ZP + 32); shadow_of ZP;
                 shadow_of (ZP + 8); ZP + 8; shadow_of (S + 96); S + 96; shadow_of (S + 104); S + 104]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4b5c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 17 conjuncts, sum 3.22 s u (round c5v); ranges of 5 from the last *)
    21: symF_go.
    20: symF_go.
    19: symF_go.
    18: symF_go.
    17: symF_go.
    12-16: symF_go.
    7-11: symF_go.
    5-6: symF_go.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 34 conjuncts, sum 1.93 s u (round c5v); ranges of 17 from the last *)
    20-36: symF_go.
    3-19: symF_go.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 36 conjuncts, sum 3.81 s u (round c5v); ranges of 9 from the last *)
    28-36: symF_go.
    19-27: symF_go.
    10-18: symF_go.
    1-9: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was sh_rd / sh_sep / side: 6.3 s) *)
    17: (try sh_rd; try sh_sep; try side).
    16: (try sh_rd; try sh_sep; try side).
    15: (try sh_rd; try sh_sep; try side).
    14: (try sh_rd; try sh_sep; try side).
    13: (try sh_rd; try sh_sep; try side).
    12: (try sh_rd; try sh_sep; try side).
    11: (try sh_rd; try sh_sep; try side).
    10: (try sh_rd; try sh_sep; try side).
    9: (try sh_rd; try sh_sep; try side).
    8: (try sh_rd; try sh_sep; try side).
    7: (try sh_rd; try sh_sep; try side).
    6: (try sh_rd; try sh_sep; try side).
    5: (try sh_rd; try sh_sep; try side).
    4: (try sh_rd; try sh_sep; try side).
    3: (try sh_rd; try sh_sep; try side).
    2: (try sh_rd; try sh_sep; try side).
    1: (try sh_rd; try sh_sep; try side).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALV1R" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-IALV1R" T end; fail]|].
    fr_done Hfr.
  Qed.
End Lv1r.

Section Lv1t.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S left have out inn tin tout tot : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Ho : left <= out < 2 ^ 31.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis Htin : 0 <= tin < 2 ^ 64.
  Hypothesis Htout : 0 <= tout < 2 ^ 64.
  Hypothesis Htot : 0 <= tot < 2 ^ 64.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C400 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis C376 : cell s6a_segs M (FA + 432) 8 out.
  Hypothesis C352 : cell s6a_segs M (FA + 336) 8 inn.
  Hypothesis C264 : cell s6a_segs M (FA + 256) 8 (ZP + 40).
  Hypothesis C304 : cell s6a_segs M (FA + 296) 8 (S + 48).
  Hypothesis CZ16 : cell s6a_segs M (ZP + 16) 8 tin.
  Hypothesis CZ40 : cell s6a_segs M (ZP + 40) 8 tout.
  Hypothesis CS40 : cell s6a_segs M (S + 48) 8 tot.
  Hypothesis WZ : forall x : word, ZP <= bv_unsigned x < ZP + 112 -> M x <> None.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (*     (         ): pre in three sentences (pre. pre_b. pre_c.; was one, over 2 s) *)
  Local Ltac pre :=
    let hide0 H := (let T := type of H in change (lhd T) in H) in hide0 DZF; hide0 DSF; hide0 DZS;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 16) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh16;
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 40) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZZ ltac:(first [clear - HZP HS; lia | lia])) as Sh40;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 48) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ltac:(first [clear - HZP HS; lia | lia]) ZS ltac:(first [clear - HZP HS; lia | lia])) as ShS40.
  Local Ltac pre_b :=
    pose proof (shadow_of_range (ZP + 16) ltac:(first [clear - HZP HS; lia | lia])) as R16; pose proof (shadow_of_range (ZP + 40) ltac:(first [clear - HZP HS; lia | lia])) as R40;
    pose proof (shadow_of_range (S + 48) ltac:(first [clear - HZP HS; lia | lia])) as RS40;
    unfold SHB in R16, R40, RS40, H25;
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 40) AmZ AmZ ltac:(first [clear - HZP HS; lia | lia])) as A40Z;
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 48) AmS AmZ ltac:(first [clear - HZP HS; lia | lia])) as AS40Z;
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 48) AmS AmS ltac:(first [clear - HZP HS; lia | lia])) as AS40S;
    let hide H := (let T := type of H in change (lhd T) in H) in
    hide A40Z; hide AS40Z; hide AS40S.
  Local Ltac pre_c :=
    unfold lv_memT, lv1_R, lv1_A.

  (** the totals *)
  Lemma ia_lv1t :
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv1_R) M s6a_rom)
                  (mkst R' (zw lv1_A)
                        (lv_memT M ZP S (tin + (inn - have) mod 2 ^ 32) (tout + (out - left)) (tot + (out - left)))
                        s6a_rom)
      (* zlib 1.4 (                 ): a4 = &wrap (frame 384 = S + 16), s4 := out - left (the out - left of the
         totals), a1 its zero extension *)
      /\ getr R' 14 = zw (S + 16) /\ getr R' 20 = zw (out - left)
      /\ getr R' 11 = zw (out - left)
      /\ (forall q, reg_in q [11; 12; 13; 14; 15; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H25 H30 H24 HFA HZP HS Hl Hhv Ho Hin Htin Htout Htot DZF DSF DZS AmF AmZ AmS ZZ ZS
              C400 C376 C352 C264 C304 CZ16 CZ40 CS40 WZ WS Rf Rz Rs Rzsh Rsh.
    pre. pre_b. pre_c. symex_pc_lit.
    symF_open s6a_segs lv1t_C 40%nat [true; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 37%nat);
       RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 44%nat)]
      [(9, EVar 32%nat); (18, EVar 33%nat); (29, EVar 34%nat); (27, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^31); (37%nat, 2^60); (38%nat, 2^31);
       (39%nat, 2^64); (40%nat, 2^31); (41%nat, 2^60); (42%nat, 2^60); (43%nat, 2^64); (44%nat, 2^64)]
      NoRegions [FA; ZP; left; have; 0; S + 16; out; tin; inn; ZP + 40; S + 48; tout; tot]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4bcc))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 10 conjuncts, sum 1.76 s u (round c5v); ranges of 5 from the last *)
    10-14: symF_go.
    5-9: symF_go.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 21 conjuncts, sum 1.54 s u (round c5v); ranges of 13 from the last *)
    9-21: symF_go.
    1-8: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was sh_rd / sh_sep / side / div: 9.5 s) *)
    13: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    12: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    11: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    10: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    9: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    8: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    7: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    6: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    5: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    4: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    3: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    2: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    1: (try sh_rd; try sh_sep; try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end); try side).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IALV1T" G end.
    exists R'. split; [symex_pc_lit; rewrite (Z.mod_small (out - left) (2 ^ 32)) in Hms by lia;
                      first [exact Hms | match type of Hms with ?T => idtac "HMS-IALV1T" T end; fail]|].
    split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; unfold szwrap; Z.to_euclidean_division_equations; lia]|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; unfold szwrap; Z.to_euclidean_division_equations; lia]|].
    fr_done Hfr.
  Qed.
End Lv1t.
End FXG.
