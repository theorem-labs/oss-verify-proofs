(*            (shared C5               , rules               ):                               ,                 11-15 text                        (     donor: the UNREPLAYED copy                                                             , md5                                 ,                                 row; statements equal to the       11-15 text's by that table and by name with                            ; a tactic text only: every proof rebuilt on r2 from zero over      ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzExlA2.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): EXLEN's machine walks, part 2: after NEEDBITS(16) (+0x10fc):
   length := hold (t3 = S + 92, its shadow address from frame 504), head->extra_len := hold with a record, the header crc
   test (a2 = flags & 0x200, wrap & 4 through frame 400), INITBITS (+0x1174) or CRC2 (+0x1f5c: ra saved in frame 16,
   hbuf := hold's two bytes, crc32(check, hbuf, 2) with ra = +0x1f9c; +0x1f9c: check := a0, INITBITS, the reloads; s11
   stays S + 32), FEXTRA clear (+0xaa8: head->extra := NULL with a record), and mode := EXTRA (+0x1fd8 -> +0x1ff0).
   zlib 1.4 (mmap-port           , against t1/mg-asan14-inflate.dis; offsets below): length's walk (+0x10dc) reads
   frame 488 (S + 108's shadow), frame 504 (S + 56's) and loads a5 := frame 384 (S + 16) for the wrap test; the
   header crc test (+0x1130) reads wrap through a5; CRC2 (+0x1f00) saves nothing in frame 16: s7 := &check, s6 := t4
   (left), `jal crc32` links ra = +0x1f20, and the return path's reloads end `mv t4, s6`; FEXTRA clear starts at
   +0xa8c with frame 504's load (the 1.3.1 text had x22 = (S + 56) >> 3). Each lemma names its premises with
   `Proof using`. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzExlA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac rg HR r tac := let A := fresh "A" in symex_reg HR r as A; rewrite A; tac.
(*      (           ): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sfo_acc_e := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.

Definition iex_C : Z := (addr! (AddrA.f_inflate + 0x1130)).
Definition iex_K : Z := (addr! (AddrA.f_inflate + 0x1f20)).
Definition iex_D : Z := (addr! (AddrA.f_inflate + 0x1f54)).
Definition iex_E : Z := (addr! (AddrA.f_inflate + 0x1f6c)).
Definition iexC_C : cfg := CFG [] [] [] [iex_C] [].
Definition iexD_C : cfg := CFG [] [] [] [iex_D] [].
Definition iexE_C : cfg := CFG [] [] [] [iex_E] [].
Definition iexCRC_C : cfg := CFG [] [] [] [AddrA.f_crc32] [].

(** +0x10dc: length := hold; the head cell; head->extra_len := hold with a record; a5 := frame 384 (S + 16) *)
Section Len.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3).
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 16).
  Hypothesis W92 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 108) ltac:(lia)) as R92;
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    rewrite shadow_of_div in R92, R48; unfold SHB in R92, R48;
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]);
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

  (** no record *)
  Lemma iex_len0 : cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_L) M s6a_rom)
                 (mkst R' (zw iex_C) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 hold)) s6a_rom)
      /\ getr R' 15 = zw (S + 16) /\ (forall q, reg_in q [11; 15]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H28 H26 H31 HFA HS HSa Hh DS AmS Zs C488 C504 C384 W92 FpF FpS FpSs.
    intros C48. pre. unfold iex_L, iex_C.
    symexF_open s6a_segs iexC_C 20%nat [true; true; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (31, EVar 34%nat); (20, EVar 35%nat); (7, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^45); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^45); (37%nat, 2^48); (38%nat, 2^48)]
      NoRegions [FA; (S + 108) / 2 ^ 3; S + 108; hold; (S + 56) / 2 ^ 3; S + 56; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x10dc))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LEN0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LEN0" T end; fail]|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** a record at hd: head->extra_len := hold too *)
  Lemma iex_len1 : forall hd, cell s6a_segs M (S + 56) 8 hd -> 0 < hd < 2 ^ 47 -> hd mod 8 = 0 ->
    LayoutA.amem_rng hd 80 -> shz0 s6a_segs M hd 80 ->
    (forall y : word, hd + 32 <= bv_unsigned y < hd + 36 -> M y <> None) ->
    (S + 7176 <= hd \/ hd + 80 <= S) ->
    rng RNG hd 80 -> rng RNG (hd / 2 ^ 3 + 2147450880) 10 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_L) M s6a_rom)
                 (mkst R' (zw iex_C) (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 hold)) (zw (hd + 32))
                                             (Z_to_le_bytes 4 hold)) s6a_rom)
      /\ getr R' 15 = zw (S + 16) /\ (forall q, reg_in q [11; 13; 15]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H28 H26 H31 HFA HS HSa Hh DS AmS Zs C488 C504 C384 W92 FpF FpS FpSs.
    intros hd C48 Hhd Hhda AmH ZH WH DSH FpH FpHs. pre. pose proof AmH as AmH'.
    pose proof (ia_shadow_of_range (hd + 32) ltac:(lia)) as R32. rewrite shadow_of_div in R32. unfold SHB in R32.
    unfold iex_L, iex_C.
    symexF_open s6a_segs iexC_C 20%nat [true; true; false; true]
      [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 38%nat);
       RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (31, EVar 34%nat); (20, EVar 35%nat); (7, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^45); (34%nat, 2^48); (35%nat, 2^64); (36%nat, 2^45); (37%nat, 2^48); (38%nat, 2^47);
       (39%nat, 2^48)]
      NoRegions [FA; (S + 108) / 2 ^ 3; S + 108; hold; (S + 56) / 2 ^ 3; S + 56; hd; S + 16] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x10dc))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LEN1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LEN1" T end; fail]|].
    split; [rg HR (15%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End Len.

(** +0x1130: the header crc off: FHCRC clear, or wrap & 4 clear (a5 = S + 16, its shadow checked); INITBITS, to
    +0x1f54 *)
Section HcOff.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S fl wrap : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H12 : getr R 12 = zw fl.
  Hypothesis H15 : getr R 15 = zw (S + 16).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hf : 0 <= fl < 2 ^ 32.
  Hypothesis Hw : 0 <= wrap < 8.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis Cw : cell s6a_segs M (S + 16) 1 wrap.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 16) ltac:(lia)) as R16;
    rewrite shadow_of_div in R16; unfold SHB in R16.

  Lemma iex_hc_off : Z.land fl 512 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_C) M s6a_rom) (mkst R' (zw iex_D) M s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0 /\ (forall q, reg_in q [11; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H12 HFA HS Hf Hw.
    intros Hf0. unfold iex_C, iex_D.
    symexF s6a_segs iexD_C 10%nat [true] (@nil (option expr)) [(12, EVar 32%nat)] [(32%nat, 2^32)]
      NoRegions [fl] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1130))) M s6a_rom) R' HR Hfr Hms.
    all: try side. all: try symexF_acc. all: try exact Hf0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HCOFF" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HCOFF" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  Lemma iex_hc_w0 : Z.land fl 512 <> 0 -> Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_C) M s6a_rom) (mkst R' (zw iex_D) M s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0
      /\ (forall q, reg_in q [11; 13; 19; 20]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H12 H15 HFA HS HSa Hf Hw AmS Zs Cw FpF FpS FpSs.
    intros Hf1 Hw0. pre. unfold iex_C, iex_D.
    symexF s6a_segs iexD_C 20%nat [false; true; false] [RVal (ELit 0); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (12, EVar 33%nat); (15, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 2^48); (35%nat, 8)]
      NoRegions [FA; fl; S + 16; wrap] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1130))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf1. all: try exact Hw0.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HCW0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HCW0" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.

  (** the header crc on (+0x1f00): hbuf := hold's two bytes, s7 := &check (S + 40, frame 392), s3 := its shadow
      address, s6 := t4 (left), the call crc32(check, hbuf, 2) (`jal` at +0x1f1c, ra = +0x1f20) *)
  Variables (NF hold left ck : Z).
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis Hck : 0 <= ck < 2 ^ 64.
  Hypothesis HNF : 0 < NF < 2 ^ 47.
  Hypothesis HNFa : NF mod 32 = 0.
  Hypothesis DNS : NF + 64 <= S \/ S + 7176 <= NF.
  Hypothesis DNF : NF + 64 <= FA \/ FA + 640 <= NF.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C56 : cell s6a_segs M (FA + 56) 8 (NF + 32).
  Hypothesis Cck : cell s6a_segs M (S + 40) 8 ck.
  Hypothesis WN : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M y <> None.
  Hypothesis FpN : rng RNG NF 64.
  Hypothesis AmN : LayoutA.amem_rng NF 64.

  Lemma iex_hc_on : Z.land fl 512 <> 0 -> Z.land wrap 4 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_C) M s6a_rom)
      (mkst R' (zw AddrA.f_crc32)
         (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 1 hold)) (zw (NF + 33)) (Z_to_le_bytes 1 (hold / 2 ^ 8)))
         s6a_rom)
      /\ getr R' 1 = zw iex_K /\ getr R' 10 = zw ck /\ getr R' 11 = zw (NF + 32) /\ getr R' 12 = zw 2
      /\ getr R' 23 = zw (S + 40) /\ getr R' 19 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R' 22 = zw left
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19; 22; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H12 H15 HFA HFAa HS HSa Hf Hw DS AmS AmF Zs Cw FpF FpS FpSs
    H26 H30 Hh Hl Hck HNF HNFa DNS DNF C416 C56 Cck WN FpN AmN.
    intros Hf1 Hw1. pre. pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32.
    rewrite shadow_of_div in R32. unfold SHB in R32. unfold iex_C, iex_K.
    pose proof AmN as AmN'. unfold LayoutA.amem_rng, SHB, LayoutA.HIGHMEM_LO in AmN'.
    pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
    assert (D32 : 0 <= (S + 40) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    symexF_open s6a_segs iexCRC_C 40%nat [false; true; true; true]
      [RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (12, EVar 33%nat); (15, EVar 34%nat); (20, EVar 36%nat);
       (29, EVar 37%nat)]
      [(32%nat, 2^59); (33%nat, 2^32); (34%nat, 2^48); (35%nat, 8); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^64)]
      NoRegions [FA; fl; S + 16; wrap; hold; left; S + 40; NF + 32; ck] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1130))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc. all: try exact Hf1. all: try exact Hw1.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HCON" G end.
    exists R'. split; [symex_pc_lit; replace (NF + 33) with (NF + 32 + 1) by lia;
                       first [exact Hms | match type of Hms with ?T => idtac "HMS-HCON" T end; fail]|].
    split; [rg HR (1%bv : reg) ltac:(reflexivity)|]. split; [rg HR (10%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (11%bv : reg) ltac:(reflexivity)|]. split; [rg HR (12%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (23%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (19%bv : reg) ltac:(first [reflexivity | f_equal; rewrite ?Z.shiftr_div_pow2 by lia; lia])|].
    split; [rg HR (22%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End HcOff.

(** +0x1f20, crc32's return a0 = c1: check := c1, INITBITS, the reloads (t4 := s6), to +0x1f54 *)
Section HcRet.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK c1 left : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw c1.
  Hypothesis H19 : getr R 19 = zw ((S + 40) / 2 ^ 3 + 2147450880).
  Hypothesis H27 : getr R 23 = zw (S + 40).
  Hypothesis H22 : getr R 22 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis HFK : 0 <= FK < 2 ^ 63.
  Hypothesis Hc1 : 0 <= c1 < 2 ^ 64.
  Hypothesis Hl : 0 <= left < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C440 : cell s6a_segs M (FA + 456) 8 (S + 28).
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis C472 : cell s6a_segs M (FA + 464) 8 (S + 108).
  Hypothesis C480 : cell s6a_segs M (FA + 480) 8 (S + 56).
  Hypothesis WS : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma iex_hc_ret :
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_K) M s6a_rom)
                 (mkst R' (zw iex_D) (wbytes M (zw (S + 40)) (Z_to_le_bytes 8 c1)) s6a_rom)
      /\ getr R' 20 = zw 0 /\ getr R' 19 = zw 0 /\ getr R' 10 = zw FK /\ getr R' 1 = zw (S + 8)
      /\ getr R' 29 = zw left /\ getr R' 28 = zw (S + 28) /\ getr R' 31 = zw (S + 108) /\ getr R' 7 = zw (S + 56)
      /\ getr R' 30 = zw ((S + 8) / 2 ^ 3 + 2147450880)
      /\ (forall q, reg_in q [1; 10; 11; 19; 30; 20; 31; 28; 29; 7]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H10 H19 H27 H22 HFA HS HSa HFK Hc1 Hl DS AmS Zs
    C424 C432 C440 C456 C472 C480 WS FpF FpS FpSs.
    unfold SHB in H25. pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 40) ltac:(lia)) as R32. rewrite shadow_of_div in R32. unfold SHB in R32.
    pose proof AmS as AmS2. unfold LayoutA.amem_rng, SHB in AmS2.
    assert (D8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 44) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold iex_K, iex_D.
    symexF_open s6a_segs iexD_C 30%nat [true]
      [RVal (ELit 0); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat);
       RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (10, EVar 39%nat); (19, EVar 40%nat); (23, EVar 41%nat);
       (22, EVar 42%nat)]
      [(32%nat, 2^59); (33%nat, 2^63); (34%nat, 2^48); (35%nat, 2^60); (36%nat, 2^48); (37%nat, 2^48);
       (38%nat, 2^48); (39%nat, 2^64); (40%nat, 2^60); (41%nat, 2^48); (42%nat, 2^64)]
      NoRegions [FA; FK; S + 8; (S + 8) / 2 ^ 3 + 2147450880; S + 28; S + 108; S + 56; c1;
                 (S + 40) / 2 ^ 3 + 2147450880; S + 40; left] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1f20))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc_e. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-HCRET" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-HCRET" T end; fail]|].
    split; [rg HR (20%bv : reg) ltac:(reflexivity)|]. split; [rg HR (19%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (10%bv : reg) ltac:(reflexivity)|]. split; [rg HR (1%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (29%bv : reg) ltac:(reflexivity)|]. split; [rg HR (28%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (31%bv : reg) ltac:(reflexivity)|]. split; [rg HR (7%bv : reg) ltac:(reflexivity)|].
    split; [rg HR (30%bv : reg) ltac:(reflexivity)|].
    fr_done Hfr.
  Qed.
End HcRet.

(** FEXTRA clear (+0xa8c): frame 504 = (S + 56) >> 3 (the head cell's shadow, checked); head->extra := NULL with a
    record; to +0x1f54 *)
Section NoExt.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H31 : getr R 7 = zw (S + 56).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C504 : cell s6a_segs M (FA + 504) 8 ((S + 56) / 2 ^ 3).
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    unfold SHB in H25; pose proof AmS as AmS';
    pose proof (ia_shadow_of_range (S + 56) ltac:(lia)) as R48;
    rewrite shadow_of_div in R48; unfold SHB in R48;
    assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 45) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

  Lemma iex_noext0 : cell s6a_segs M (S + 56) 8 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_N) M s6a_rom) (mkst R' (zw iex_D) M s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 HFA HS HSa AmS Zs C504 FpF FpS FpSs.
    intros C48. pre. unfold iex_N, iex_D.
    symexF s6a_segs iexD_C 20%nat [true; false] [RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xa8c))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOEXT0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-NOEXT0" T end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma iex_noext1 : forall hd, cell s6a_segs M (S + 56) 8 hd -> 0 < hd < 2 ^ 47 -> hd mod 8 = 0 ->
    LayoutA.amem_rng hd 80 -> shz0 s6a_segs M hd 80 ->
    (forall y : word, hd + 24 <= bv_unsigned y < hd + 32 -> M y <> None) ->
    rng RNG hd 80 -> rng RNG (hd / 2 ^ 3 + 2147450880) 10 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_N) M s6a_rom)
                 (mkst R' (zw iex_D) (wbytes M (zw (hd + 24)) (Z_to_le_bytes 8 0)) s6a_rom)
      /\ (forall q, reg_in q [11; 12]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H31 HFA HS HSa AmS Zs C504 FpF FpS FpSs.
    intros hd C48 Hhd Hhda AmH ZH WH FpH FpHs. pre. pose proof AmH as AmH'.
    pose proof (ia_shadow_of_range (hd + 24) ltac:(lia)) as R24. rewrite shadow_of_div in R24. unfold SHB in R24.
    unfold iex_N, iex_D.
    symexF_open s6a_segs iexD_C 20%nat [true; true; true]
      [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (21, ELit 2147450880); (7, EVar 33%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^45); (35%nat, 2^47)]
      NoRegions [FA; S + 56; (S + 56) / 2 ^ 3; hd] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0xa8c))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-NOEXT1" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-NOEXT1" T end; fail]|].
    fr_done Hfr.
  Qed.
End NoExt.

(** +0x1fd8: mode := EXTRA (slot 488 - 24), on into EXTRA's code (+0x1ff0) *)
Section Mode.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HFAa : FA mod 32 = 0.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis DS : S + 7176 <= FA \/ FA + 640 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA 640.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 16209.
  Hypothesis W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> M y <> None.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 640.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma iex_mode :
    exists R', mstepsF s6a_segs RNG (mkst R (zw iex_D) M s6a_rom)
                 (mkst R' (zw iex_E) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 16185)) s6a_rom)
      /\ (forall q, reg_in q [11]%bv = false -> getr R' q = getr R q).
  Proof.
    pose proof AmS as AmS'.
    pose proof (ia_shadow_of_range (S + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8. unfold SHB in R8.
    unfold iex_D, iex_E.
    symexF s6a_segs iexE_C 10%nat [true] [RVal (ELit 0); RVal (ELit 16209)]
      [(9, EVar 32%nat); (1, EVar 33%nat); (30, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60)]
      NoRegions [FA; S + 8; (S + 8) / 2 ^ 3 + 2147450880] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1f54))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd. all: try sh_sep. all: try side. all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-MODE" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-MODE" T end; fail]|].
    fr_done Hfr.
  Qed.
End Mode.
End FXG.
