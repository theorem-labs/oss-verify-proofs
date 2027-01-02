(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflCtx6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 


Definition IA_JTAB : Z := AddrAS.a_inflate_4.
Definition iajt_pcs : list Z :=
  [pca_arm HEAD; pca_arm FLAGS; pca_arm TIME; pca_arm OS; pca_arm EXLEN; pca_arm EXTRA; pca_arm NAME; pca_arm COMMENT;
   pca_arm HCRC; pca_arm DICTID; pca_arm DICT; pca_arm TYPE; pca_arm TYPEDO; pca_arm STORED; pca_arm COPY_;
   pca_arm COPY; pca_arm TABLE; pca_arm LENLENS; pca_arm CODELENS; pca_arm LEN_; pca_arm LEN; pca_arm LENEXT;
   pca_arm DIST; pca_arm DISTEXT; pca_arm MATCH; pca_arm LIT; pca_arm CHECK; pca_arm LENGTH; pca_arm DONE; pca_arm BAD;
   pca_arm MEM].
Definition iajt_off (k : Z) : Z := nth (Z.to_nat k) iajt_pcs 0 - IA_JTAB.

Lemma iajt_chk : chk_rom s6a_segs IA_JTAB (ctab_byte iajt_off) (4 * 31) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma iajt_cells : forall mem, roda_clear mem -> cells s6a_segs mem IA_JTAB 4 4 31 iajt_off.
Proof.
  intros mem HM. apply (rom_code_cells s6a_segs IA_JTAB iajt_off 31 mem iajt_chk); [| unfold IA_JTAB; lia | unfold IA_JTAB; lia].
  intros x Hx. apply HM. unfold IA_JTAB, RODA_LO, RODA_HI in *. lia.
Qed.

Lemma iajt_read : forall mem (a : Z) k e,
  roda_clear mem -> 0 <= k < 31 -> a = IA_JTAB + 4 * k -> e = iajt_off k -> 0 <= e < 2 ^ 31 ->
  exists bs, rdn s6a_segs mem (zw a) 4 = Some bs /\ bytes_le_to_Z bs = e.
Proof.
  intros mem a k e HM Hk -> -> Hr. pose proof (iajt_cells mem HM k Hk) as C. unfold cell in C.
  eexists. split; [exact C|]. rewrite bytes_le_Z_to_le by lia. apply Z.mod_small.
  change (8 * Z.of_nat 4) with 32. lia.
Qed.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Local Ltac dside Hrod :=
  lazymatch goal with
  | |- exists bs, rdn s6a_segs ?m (zw ?a) 4 = Some bs /\ bytes_le_to_Z bs = ?e =>
      let k := eval vm_compute in ((a - IA_JTAB) / 4) in
      apply (iajt_read m a k e Hrod); [lia | unfold IA_JTAB; lia | vm_compute; reflexivity | lia]
  end.

Definition pca_disp_k : Z := (addr! (AddrAS.f_inflate + 0x484)).
Definition iaD1_C : cfg := CFG [] [] [] [pca_disp_k] [].
Definition iaD_C : cfg := CFG [] [] [] iajt_pcs [].

 
Definition ia_tmode (m : Z) : Prop := HEAD <= m <= MEM.

 


Local Ltac wa_walk FA S R M RNG :=
  let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch goal with
  | Cm : cell _ _ _ 4 ?m |- _ =>
      symexF s6a_segs iaD1_C 20%nat [true]
        [RVal (ELit 0); RVal (ELit m); RVal (ELit (2 ^ 64 - HEAD))]
        [(9, EVar 32%nat); (1, EVar 33%nat); (30, EVar 34%nat)]
        [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62)]
        NoRegions [FA; S + 8; shadow_of (S + 8)] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x46c))) M s6a_rom) R' HR Hfr Hms
  end.
Local Ltac wb_walk FA S R M RNG nx H11 :=
  let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  lazymatch type of H11 with
  | getr _ _ = zw ?k =>
      let e := eval vm_compute in (iajt_off k) in
      symexF s6a_segs iaD_C 20%nat [true] [RVal (EVar 35%nat); RVal (ELit e)]
        [(9, EVar 32%nat); (11, ELit k); (7, EVar 33%nat); (31, EVar 34%nat)]
        [(32%nat, 2 ^ 62); (33%nat, 2 ^ 62); (34%nat, 2 ^ 62); (35%nat, 2 ^ 63)]
        NoRegions [FA; S + 56; S + 108; nx] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAS.f_inflate + 0x484))) M s6a_rom) R' HR Hfr Hms
  end.

Lemma ia_disp_a_p1 : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  16180 <= m <= 16187 ->
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw pca_disp_k) M s6a_rom)
    /\ getr R' 11 = zw (m - HEAD) /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H7 H22 HFA HFAa HS HSa D1 Csh Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as Hsh. unfold SHB in Hsh.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16180 \/ m = 16181 \/ m = 16182 \/ m = 16183 \/ m = 16184 \/ m = 16185 \/ m = 16186 \/ m = 16187) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  8: wa_walk FA S R M RNG.
  7: wa_walk FA S R M RNG.
  6: wa_walk FA S R M RNG.
  5: wa_walk FA S R M RNG.
  4: wa_walk FA S R M RNG.
  3: wa_walk FA S R M RNG.
  2: wa_walk FA S R M RNG.
  1: wa_walk FA S R M RNG.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a_p2 : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  16188 <= m <= 16195 ->
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw pca_disp_k) M s6a_rom)
    /\ getr R' 11 = zw (m - HEAD) /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H7 H22 HFA HFAa HS HSa D1 Csh Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as Hsh. unfold SHB in Hsh.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16188 \/ m = 16189 \/ m = 16190 \/ m = 16191 \/ m = 16192 \/ m = 16193 \/ m = 16194 \/ m = 16195) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  8: wa_walk FA S R M RNG.
  7: wa_walk FA S R M RNG.
  6: wa_walk FA S R M RNG.
  5: wa_walk FA S R M RNG.
  4: wa_walk FA S R M RNG.
  3: wa_walk FA S R M RNG.
  2: wa_walk FA S R M RNG.
  1: wa_walk FA S R M RNG.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a_p3 : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  16196 <= m <= 16203 ->
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw pca_disp_k) M s6a_rom)
    /\ getr R' 11 = zw (m - HEAD) /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H7 H22 HFA HFAa HS HSa D1 Csh Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as Hsh. unfold SHB in Hsh.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16196 \/ m = 16197 \/ m = 16198 \/ m = 16199 \/ m = 16200 \/ m = 16201 \/ m = 16202 \/ m = 16203) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  8: wa_walk FA S R M RNG.
  7: wa_walk FA S R M RNG.
  6: wa_walk FA S R M RNG.
  5: wa_walk FA S R M RNG.
  4: wa_walk FA S R M RNG.
  3: wa_walk FA S R M RNG.
  2: wa_walk FA S R M RNG.
  1: wa_walk FA S R M RNG.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a_p4 : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  16204 <= m <= 16210 ->
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw pca_disp_k) M s6a_rom)
    /\ getr R' 11 = zw (m - HEAD) /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm H9 H7 H22 HFA HFAa HS HSa D1 Csh Cm C464 Rf Rs Rsh.
  pose proof (cell_neg8 M _ HEAD C464 ltac:(unfold HEAD; lia)) as C464'.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as Hsh. unfold SHB in Hsh.
  unfold pca_disp, pca_disp_k. symex_pc_lit.
  assert (Hm' : m = 16204 \/ m = 16205 \/ m = 16206 \/ m = 16207 \/ m = 16208 \/ m = 16209 \/ m = 16210) by lia.
  clear Hm.
  repeat (destruct Hm' as [-> | Hm']); [.. | subst m].
  7: wa_walk FA S R M RNG.
  6: wa_walk FA S R M RNG.
  5: wa_walk FA S R M RNG.
  4: wa_walk FA S R M RNG.
  3: wa_walk FA S R M RNG.
  2: wa_walk FA S R M RNG.
  1: wa_walk FA S R M RNG.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPA" G end.
  all: exists R'; split; [symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (11%bv : reg) as A; rewrite A; apply bv_eq; vm_compute; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_a : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S : Z),
  ia_tmode m ->
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom) (mkst R' (zw pca_disp_k) M s6a_rom)
    /\ getr R' 11 = zw (m - HEAD) /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S Hm. unfold ia_tmode, HEAD, MEM in Hm.
  destruct (Z_lt_le_dec m 16188) as [Q1|Q1]; [exact (ia_disp_a_p1 RNG m R M FA S ltac:(lia))|].
  destruct (Z_lt_le_dec m 16196) as [Q2|Q2]; [exact (ia_disp_a_p2 RNG m R M FA S ltac:(lia))|].
  destruct (Z_lt_le_dec m 16204) as [Q3|Q3]; [exact (ia_disp_a_p3 RNG m R M FA S ltac:(lia))|].
  exact (ia_disp_a_p4 RNG m R M FA S ltac:(lia)).
Qed.



Lemma ia_disp_b_p1 : forall (RNG : footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  0 <= k <= 7 ->
  roda_clear M -> getr R 9 = zw FA -> getr R 11 = zw k -> getr R 7 = zw (S + 56) -> getr R 31 = zw (S + 108) ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 -> 0 <= nx < 2 ^ 63 ->
  cell s6a_segs M (FA + 496) 8 nx ->
  (forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None) ->
  (forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None) ->
  rng RNG FA 512 -> rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo)) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp_k) M s6a_rom)
                   (mkst R' (zw (pca_arm (k + HEAD)))
                         (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                                 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw (-3) /\ getr R' 12 = zw (Z.shiftr (S + 108) 3)
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG k R M FA S nx Hk Hrod H9 H11 H31 H28 HFA HS Hnx C496 WF WF2 Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  8: wb_walk FA S R M RNG nx H11.
  7: wb_walk FA S R M RNG nx H11.
  6: wb_walk FA S R M RNG nx H11.
  5: wb_walk FA S R M RNG nx H11.
  4: wb_walk FA S R M RNG nx H11.
  3: wb_walk FA S R M RNG nx H11.
  2: wb_walk FA S R M RNG nx H11.
  1: wb_walk FA S R M RNG nx H11.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b_p2 : forall (RNG : footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  8 <= k <= 15 ->
  roda_clear M -> getr R 9 = zw FA -> getr R 11 = zw k -> getr R 7 = zw (S + 56) -> getr R 31 = zw (S + 108) ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 -> 0 <= nx < 2 ^ 63 ->
  cell s6a_segs M (FA + 496) 8 nx ->
  (forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None) ->
  (forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None) ->
  rng RNG FA 512 -> rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo)) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp_k) M s6a_rom)
                   (mkst R' (zw (pca_arm (k + HEAD)))
                         (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                                 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw (-3) /\ getr R' 12 = zw (Z.shiftr (S + 108) 3)
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG k R M FA S nx Hk Hrod H9 H11 H31 H28 HFA HS Hnx C496 WF WF2 Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  8: wb_walk FA S R M RNG nx H11.
  7: wb_walk FA S R M RNG nx H11.
  6: wb_walk FA S R M RNG nx H11.
  5: wb_walk FA S R M RNG nx H11.
  4: wb_walk FA S R M RNG nx H11.
  3: wb_walk FA S R M RNG nx H11.
  2: wb_walk FA S R M RNG nx H11.
  1: wb_walk FA S R M RNG nx H11.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b_p3 : forall (RNG : footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  16 <= k <= 23 ->
  roda_clear M -> getr R 9 = zw FA -> getr R 11 = zw k -> getr R 7 = zw (S + 56) -> getr R 31 = zw (S + 108) ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 -> 0 <= nx < 2 ^ 63 ->
  cell s6a_segs M (FA + 496) 8 nx ->
  (forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None) ->
  (forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None) ->
  rng RNG FA 512 -> rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo)) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp_k) M s6a_rom)
                   (mkst R' (zw (pca_arm (k + HEAD)))
                         (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                                 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw (-3) /\ getr R' 12 = zw (Z.shiftr (S + 108) 3)
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG k R M FA S nx Hk Hrod H9 H11 H31 H28 HFA HS Hnx C496 WF WF2 Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/ k = 23) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  8: wb_walk FA S R M RNG nx H11.
  7: wb_walk FA S R M RNG nx H11.
  6: wb_walk FA S R M RNG nx H11.
  5: wb_walk FA S R M RNG nx H11.
  4: wb_walk FA S R M RNG nx H11.
  3: wb_walk FA S R M RNG nx H11.
  2: wb_walk FA S R M RNG nx H11.
  1: wb_walk FA S R M RNG nx H11.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b_p4 : forall (RNG : footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  24 <= k <= 30 ->
  roda_clear M -> getr R 9 = zw FA -> getr R 11 = zw k -> getr R 7 = zw (S + 56) -> getr R 31 = zw (S + 108) ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 -> 0 <= nx < 2 ^ 63 ->
  cell s6a_segs M (FA + 496) 8 nx ->
  (forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None) ->
  (forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None) ->
  rng RNG FA 512 -> rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo)) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp_k) M s6a_rom)
                   (mkst R' (zw (pca_arm (k + HEAD)))
                         (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                                 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw (-3) /\ getr R' 12 = zw (Z.shiftr (S + 108) 3)
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG k R M FA S nx Hk Hrod H9 H11 H31 H28 HFA HS Hnx C496 WF WF2 Rf Rimg.
  unfold pca_disp_k.
  assert (Hk' : k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/ k = 30) by lia.
  clear Hk.
  repeat (destruct Hk' as [-> | Hk']); [.. | subst k].
  7: wb_walk FA S R M RNG nx H11.
  6: wb_walk FA S R M RNG nx H11.
  5: wb_walk FA S R M RNG nx H11.
  4: wb_walk FA S R M RNG nx H11.
  3: wb_walk FA S R M RNG nx H11.
  2: wb_walk FA S R M RNG nx H11.
  1: wb_walk FA S R M RNG nx H11.
  all: try side.
  all: try dside Hrod.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-IADISPB" G end.
  all: exists R'; split;
    [lazymatch goal with |- mstepsF _ _ _ (mkst _ (zw ?p) _ _) => let p' := eval vm_compute in p in change p with p' end;
     symex_pc_lit; exact Hms|].
  all: split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
  all: split; [symex_reg HR (12%bv : reg) as A; rewrite A; f_equal; rewrite Z.shiftr_div_pow2 by lia; reflexivity|].
  all: first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

Lemma ia_disp_b : forall (RNG : footprint) (k : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  0 <= k <= 30 ->
  roda_clear M -> getr R 9 = zw FA -> getr R 11 = zw k -> getr R 7 = zw (S + 56) -> getr R 31 = zw (S + 108) ->
  0 < FA < 2 ^ 61 -> 0 < S < 2 ^ 61 -> 0 <= nx < 2 ^ 63 ->
  cell s6a_segs M (FA + 496) 8 nx ->
  (forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None) ->
  (forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None) ->
  rng RNG FA 512 -> rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo)) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp_k) M s6a_rom)
                   (mkst R' (zw (pca_arm (k + HEAD)))
                         (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                                 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3)))
                         s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw (-3) /\ getr R' 12 = zw (Z.shiftr (S + 108) 3)
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG k R M FA S nx Hk.
  destruct (Z_lt_le_dec k 8) as [Q1|Q1]; [exact (ia_disp_b_p1 RNG k R M FA S nx ltac:(lia))|].
  destruct (Z_lt_le_dec k 16) as [Q2|Q2]; [exact (ia_disp_b_p2 RNG k R M FA S nx ltac:(lia))|].
  destruct (Z_lt_le_dec k 24) as [Q3|Q3]; [exact (ia_disp_b_p3 RNG k R M FA S nx ltac:(lia))|].
  exact (ia_disp_b_p4 RNG k R M FA S nx ltac:(lia)).
Qed.



Lemma ia_disp : forall (RNG : footprint) (m : Z) (R : bvmap 5 word) (M : word -> option byte) (FA S nx : Z),
  ia_tmode m -> roda_clear M ->
  getr R 9 = zw FA -> getr R 1 = zw (S + 8) -> getr R 30 = zw (shadow_of (S + 8)) ->
  getr R 7 = zw (S + 56) -> getr R 31 = zw (S + 108) ->
  0 < FA < 2 ^ 61 -> FA mod 32 = 0 -> 0 < S < 2 ^ 61 -> S mod 16 = 0 -> 0 <= nx < 2 ^ 63 ->
  (S + 12 <= FA + 440 \/ FA + 448 <= S + 8) ->
  cell s6a_segs M (shadow_of (S + 8)) 1 0 -> cell s6a_segs M (S + 8) 4 m -> cell s6a_segs M (FA + 440) 8 (- HEAD) ->
  cell s6a_segs M (FA + 496) 8 nx ->
  (forall x : word, FA + 488 <= bv_unsigned x < FA + 496 -> M x <> None) ->
  (forall x : word, FA + 504 <= bv_unsigned x < FA + 512 -> M x <> None) ->
  rng RNG FA 512 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 -> rng RNG (addr! AddrAS.img_lo) (addr! (AddrAS.img_hi - AddrAS.img_lo)) ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pca_disp) M s6a_rom)
                   (mkst R' (zw (pca_arm m))
                         (wbytes (wbytes M (zw (FA + 504)) (Z_to_le_bytes 8 ((S + 56) / 2 ^ 3)))
                                 (zw (FA + 488)) (Z_to_le_bytes 8 ((S + 108) / 2 ^ 3))) s6a_rom)
    /\ getr R' 26 = zw nx /\ getr R' 23 = zw (-3) /\ getr R' 12 = zw (Z.shiftr (S + 108) 3)
    /\ (forall q, reg_in q [11; 12; 26; 23]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG m R M FA S nx Hm Hrod H9 H7 H22 H31 H28 HFA HFAa HS HSa Hnx D1 Csh Cm C464 C496 WF WF2 Rf Rs Rsh Rimg.
  destruct (ia_disp_a RNG m R M FA S Hm H9 H7 H22 HFA HFAa HS HSa D1 Csh Cm C464 Rf Rs Rsh) as (R1 & MS1 & R1_11 & FR1).
  assert (Hk : 0 <= m - HEAD <= 30) by (unfold ia_tmode, HEAD, MEM in *; lia).
  destruct (ia_disp_b RNG (m - HEAD) R1 M FA S nx Hk Hrod ltac:(rewrite (FR1 (9%bv : reg) eq_refl); exact H9) R1_11
              ltac:(rewrite (FR1 (7%bv : reg) eq_refl); exact H31) ltac:(rewrite (FR1 (31%bv : reg) eq_refl); exact H28)
              HFA HS Hnx C496 WF WF2 Rf Rimg)
    as (R2 & MS2 & R2_21 & R2_27 & R2_1 & FR2).
  replace (m - HEAD + HEAD) with m in MS2 by lia.
  exists R2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
  do 3 (split; [assumption|]).
  intros q Hq. rewrite (FR2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
  exact (FR1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
Qed.
End FXG.
