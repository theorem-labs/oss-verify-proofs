(* ZIB_P, IbA_Cl2p (mmap-port): the P twin of             (       ), re-cut on the plain image's code: CODELENS after
   the decode (+0x6b0, a2 = the entry's address, s8 = here.bits): here.val = lhu 2(entry); a length below 16 goes to
   +0x5e4: lens[have] = val, DROPBITS(here.bits), have + 1 to state + 140, s8 = 24 again; back to the loop's head
   (+0x618) or to its end (+0x560, a2 = nlen). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_Cl0p. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_Cl1p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

(* here.val off the decoded entry *)
Local Ltac val_read CA :=
  lazymatch goal with
  | |- exists bs, rdn _ _ (zw _) 2 = Some bs /\ bytes_le_to_Z bs = code_val _ =>
      apply (code_read_val DPImg.psegs _ _ _ CA)
  end.

(* the loop's end (lens[256] check, the tables) *)
Definition cl_X : Z := (addr! (AddrP.f_inflateBack + 0x514)).
Definition clHX_C : cfg := CFG [] [] [] [(addr! (AddrP.f_inflateBack + 0x584)); (addr! (AddrP.f_inflateBack + 0x514))] [].

(** a length below 16: lens[have] = val, DROPBITS(here.bits), have + 1 to a1 and state + 140; the loop's head or its
    end *)
Lemma cl_lit : forall (M : word -> option byte) (R : bvmap 5 word) (S A hold bits h nl nd here : Z),
  getr R 19 = zw S -> getr R 24 = zw (S + 168) -> getr R 12 = zw A -> getr R 18 = zw hold -> getr R 22 = zw bits ->
  getr R 25 = zw (code_bits here) ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < A -> A + 4 < 2 ^ 63 ->
  0 <= hold < 2 ^ 64 -> code_bits here <= bits < 64 -> code_val here < 16 ->
  0 <= h < 320 -> 0 <= nl <= 286 -> 0 <= nd <= 30 -> h < nl + nd ->
  cell DPImg.psegs M A 4 here ->
  cell DPImg.psegs M (S + 156) 4 h -> cell DPImg.psegs M (S + 148) 4 nl -> cell DPImg.psegs M (S + 152) 4 nd ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  exists R' pc', msteps DPImg.psegs (mkst R (zw cl_C) M s6p_rom)
      (mkst R' (zw pc') (wbytes (wbytes M (zw (S + h * 2 ^ 1 + 168)) (Z_to_le_bytes 2 (code_val here)))
                               (zw (S + 156)) (Z_to_le_bytes 4 (h + 1))) s6p_rom)
    /\ pc' = (if h + 1 <? nl + nd then cl_H else cl_X)
    /\ getr R' 18 = zw (hold / 2 ^ code_bits here) /\ getr R' 22 = zw (bits - code_bits here)
    (* zlib 1.4 (                 , STATEMENT EDIT, read off inflateBack + 0x620, + 0x554 .. + 0x580): s8 stays
       state->lens (1.3.1 had here.bits in s8 and set `s8 = 24` again here; at 1.4 here.bits is s9): no
       `x24 = 24` part, x24 not written *)
    /\ getr R' 11 = zw (h + 1) /\ getr R' 12 = zw nl /\ getr R' 13 = zw (nl + nd)
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 18; 22]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S A hold bits h nl nd here H26 H23 H12 H18 H21 H24 HS HS2 HSa HA HA2 Hh Hb Hv Hhv Hnl Hnd Hlt
    CA C140 C132 C136 W140 WL.
  unfold cl_C. symex_pc_lit.
  pose proof (code_bits_range here) as Rb. pose proof (code_val_range here) as Rv.
  assert (Srl : zalu ALU_SRL hold (code_bits here) = hold / 2 ^ code_bits here) by (apply zalu_srl_small; lia).
  destruct (Z.ltb_spec (h + 1) (nl + nd)) as [Hc|Hc].
  - symex DPImg.psegs clHX_C 40%nat [true; false]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (12, EVar 33%nat); (18, EVar 34%nat);
       (22, EVar 35%nat); (25, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 64); (37%nat, 16); (38%nat, 320);
       (39%nat, 287); (40%nat, 31)]
      NoRegions [S; A; hold; bits; code_bits here; code_val here; h; nl; nd] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x620))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try (val_read CA).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT1" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x584)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_H; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A0; rewrite A0; rewrite Srl; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex DPImg.psegs clHX_C 40%nat [true; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(19, EVar 32%nat); (24, EAdd (EVar 32%nat) (ELit 168)); (12, EVar 33%nat); (18, EVar 34%nat);
       (22, EVar 35%nat); (25, EVar 36%nat)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^64); (35%nat, 64); (36%nat, 64); (37%nat, 16); (38%nat, 320);
       (39%nat, 287); (40%nat, 31)]
      NoRegions [S; A; hold; bits; code_bits here; code_val here; h; nl; nd] NoVals F0 F0'
      (mkst R (zw (addr! (AddrP.f_inflateBack + 0x620))) M s6p_rom) R' HR Hfr Hms.
    all: try side.
    all: try (val_read CA).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT2" G end.
    exists R', (addr! (AddrP.f_inflateBack + 0x514)). split; [symex_pc_lit; exact Hms|].
    split; [unfold cl_X; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A0; rewrite A0; rewrite Srl; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (11%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    split; [symex_reg HR (12%bv : reg) as A0; rewrite A0; reflexivity|].
    split; [symex_reg HR (13%bv : reg) as A0; rewrite A0; f_equal; rewrite ?szwrap32_small by lia; lia|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
