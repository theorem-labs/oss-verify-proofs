(* E24b, IbA_Cl7 (       ): CODELENS's entry (0x5f0: have = 0), its end (0x608: mode != BAD), the "invalid bit
   length repeat" exits (0x117c / 0x1188 -> 0x520 -> dispatch), and the tables after the loop (0x95c-0xa20: lens[256]
   = 0 is "missing end-of-block"; inflate_table(LENS) with lenbits 9, then inflate_table(DISTS) with distbits 6, each
   refusal to the dispatch with its message; then mode = LEN and LEN's arm at 0xa24). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbA_Tab2 IbA_Tab4 IbA_Cl1 IbA_Cl2 IbA_Cl3 IbA_Cl4 IbA_Cl6.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Definition cl_T : Z := (addr! (AddrU.f_inflateBack + 0x938)).
Definition cl_LR : Z := (addr! (AddrU.f_inflateBack + 0x97c)).
Definition cl_DR : Z := (addr! (AddrU.f_inflateBack + 0x9e0)).
Definition clH_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x5f8))] [].
Definition clT_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0x938))] [].
Definition clD_C : cfg := CFG [] [] [] [pcb_disp] [].
Definition clIT_C : cfg := CFG [] [] [] [AddrU.f_inflate_table] [].
Definition clLEN_C : cfg := CFG [] [] [] [(addr! (AddrU.f_inflateBack + 0xa00))] [].

(** CODELENS's entry: have = 0 to state + 140, a0 = have (from s2), into the loop (nlen + ndist > 0) *)
Lemma cl_entry : forall (M : word -> option byte) (R : bvmap 5 word) (S nl nd hv : Z),
  getr R 19 = zw S -> getr R 18 = zw hv ->
  0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 257 <= nl <= 286 -> 1 <= nd <= 30 -> 0 <= hv < 2 ^ 31 ->
  (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (S + 148) 4 nl -> cell s6u_segs M (S + 152) 4 nd ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw pcb_cl) M s6u_rom)
      (mkst R' (zw cl_H) (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 0)) s6u_rom)
    /\ getr R' 10 = zw hv /\ getr R' 12 = zw nl
    /\ (forall q, reg_in q [10; 11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R S nl nd hv H26 H18 HS HS2 HSa Hnl Hnd Hhv OS Rod C132 C136 W140.
  unfold pcb_cl, cl_H. symex_pc_lit.
  assert (Nm : szwrap 32 (0 - nl) mod 2 ^ 64 = 2 ^ 64 - nl).
  { rewrite szwrap32_small by lia. symmetry; apply (Z.mod_unique _ _ (-1)); lia. }
  symex s6u_segs clH_C 20%nat [true] [RVal (EVar 33%nat); RVal (EVar 34%nat)]
    [(19, EVar 32%nat); (18, EVar 35%nat)]
    [(32%nat, 2^63); (33%nat, 287); (34%nat, 31); (35%nat, 2^31)]
    NoRegions [S; nl; nd; hv] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x5cc))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: try (rewrite Nm; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EN" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** the loop's end with mode TABLE: on to the tables *)
Lemma cl_exit : forall (M : word -> option byte) (R : bvmap 5 word) (FR S : Z),
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  cell s6u_segs M (S + 8) 4 TABLE -> cell s6u_segs M (FR + 64) 8 BAD ->
  exists R', msteps s6u_segs (mkst R (zw cl_X) M s6u_rom) (mkst R' (zw cl_T) M s6u_rom)
    /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S H2 H26 HFR HFRa HS HS2 HSa Cm Cbad.
  unfold cl_X, cl_T. symex_pc_lit. unfold TABLE, BAD in *.
  symex s6u_segs clT_C 10%nat [true] [RVal (ELit 16196); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63)]
    NoRegions [FR; S] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x5e4))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EX" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** "invalid bit length repeat" (from the repeat's check at 0x117c, or from 16 with have = 0 at 0x1188) *)
Lemma cl_bad_rep : forall (M : word -> option byte) (R : bvmap 5 word) (pc FR S ZP : Z),
  (pc = cl_B17 \/ pc = cl_B16) ->
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw pc) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_12))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R pc FR S ZP Hpc H2 H26 HFR HFRa HS HSa HZ HZa D1 D2 CZ Cbad WZ WM.
  unfold pcb_disp. unfold BAD in Cbad |- *.
  destruct Hpc as [-> | ->]; [unfold cl_B17 | unfold cl_B16]; symex_pc_lit.
  - symex s6u_segs clD_C 20%nat (@nil bool) [RVal (EVar 34%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1144))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BR1" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
  - symex s6u_segs clD_C 20%nat (@nil bool) [RVal (EVar 34%nat); RVal (ELit 16209); RVal (ELit 16209)]
      [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
      NoRegions [FR; S; ZP] NoVals F0 F0'
      (mkst R (zw (addr! (AddrU.f_inflateBack + 0x1150))) M s6u_rom) R' HR Hfr Hms.
    all: try side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-BR2" G end.
    exists R'. split; [exact Hms|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
    first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** lens[256] = 0: "invalid code -- missing end-of-block" *)
Lemma cl_tab_noeob : forall (M : word -> option byte) (R : bvmap 5 word) (FR S ZP : Z),
  getr R 2 = zw FR -> getr R 19 = zw S ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 63 -> ZP mod 8 = 0 ->
  (ZP + 56 <= S + 8 \/ S + 16 <= ZP + 48) -> (ZP + 56 <= FR \/ FR + 256 <= ZP + 48) ->
  cell s6u_segs M (FR + 128) 8 (S + 168) -> cell s6u_segs M (S + 680) 2 0 ->
  cell s6u_segs M (FR + 72) 8 ZP -> cell s6u_segs M (FR + 64) 8 BAD ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_T) M s6u_rom)
    (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrU.a_inflateBack_7))
                                   (zw (S + 8)) (Z_to_le_bytes 4 BAD)) s6u_rom)
    /\ getr R' 11 = zw BAD
    /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S ZP H2 H26 HFR HFRa HS HS2 HSa HZ HZa D1 D2 C128 C664 CZ Cbad WZ WM.
  unfold cl_T, pcb_disp. symex_pc_lit. unfold BAD in Cbad |- *.
  symex s6u_segs clD_C 20%nat [false; true]
    [RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 16209); RVal (ELit 16209)]
    [(2, EVar 32%nat); (19, EVar 33%nat)] [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63)]
    NoRegions [FR; S; ZP] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x938))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NE" G end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.

(** lens[256] != 0: lencode = next = codes, lenbits = 9, then inflate_table(LENS, lens, nlen, &next, &lenbits,
    work) (ra = 0x9a0, s2 = have) *)
Lemma cl_tab_lcall : forall (M : word -> option byte) (R : bvmap 5 word) (FR S nl e hv : Z),
  getr R 2 = zw FR -> getr R 19 = zw S -> getr R 12 = zw nl -> getr R 10 = zw hv ->
  0 < FR < 2 ^ 63 -> FR mod 16 = 0 -> 0 < S -> S + 7176 < 2 ^ 63 -> S mod 16 = 0 ->
  0 <= nl <= 286 -> 0 < e < 65536 -> 0 <= hv < 2 ^ 31 ->
  (S + 7176 <= FR \/ FR + 256 <= S) -> (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) -> rod6_clear M ->
  cell s6u_segs M (FR + 128) 8 (S + 168) -> cell s6u_segs M (S + 680) 2 e ->
  cell s6u_segs M (FR + 16) 8 (S + 1384) -> cell s6u_segs M (FR + 32) 8 (S + 160) ->
  cell s6u_segs M (FR + 112) 8 (S + 136) -> cell s6u_segs M (FR + 24) 8 (S + 808) ->
  (forall x : word, S + 120 <= bv_unsigned x < S + 168 -> M x <> None) ->
  exists R', msteps s6u_segs (mkst R (zw cl_T) M s6u_rom)
    (mkst R' (zw AddrU.f_inflate_table)
       (wbytes (wbytes (wbytes M (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384))) (zw (S + 136)) (Z_to_le_bytes 4 9))
               (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384))) s6u_rom)
    /\ getr R' 10 = zw 1 /\ getr R' 11 = zw (S + 168) /\ getr R' 12 = zw nl /\ getr R' 13 = zw (S + 160)
    /\ getr R' 14 = zw (S + 136) /\ getr R' 15 = zw (S + 808) /\ getr R' 1 = zw cl_LR /\ getr R' 18 = zw hv
    /\ (forall q, reg_in q [1; 10; 11; 13; 14; 15; 18]%bv = false -> getr R' q = getr R q).
Proof.
  intros M R FR S nl e hv H2 H26 H12 H10 HFR HFRa HS HS2 HSa Hnl He Hhv DfS OS Rod C128 C664 C16 C32 C112 C24 WS.
  unfold cl_T, cl_LR. symex_pc_lit.
  symex s6u_segs clIT_C 30%nat [false; false]
    [RVal (EAdd (EVar 33%nat) (ELit 168)); RVal (EVar 35%nat); RVal (EAdd (EVar 33%nat) (ELit 1384));
     RVal (EAdd (EVar 33%nat) (ELit 160)); RVal (EAdd (EVar 33%nat) (ELit 136)); RVal (EAdd (EVar 33%nat) (ELit 808))]
    [(2, EVar 32%nat); (19, EVar 33%nat); (12, EVar 34%nat); (10, EVar 36%nat)]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 287); (35%nat, 65536); (36%nat, 2^31)]
    NoRegions [FR; S; nl; e; hv] NoVals F0 F0'
    (mkst R (zw (addr! (AddrU.f_inflateBack + 0x938))) M s6u_rom) R' HR Hfr Hms.
  all: try side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LC" G end.
  match type of Hms with ?T => idtac "HMS-LC" T end.
  exists R'. split; [exact Hms|].
  split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (13%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (14%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (15%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
