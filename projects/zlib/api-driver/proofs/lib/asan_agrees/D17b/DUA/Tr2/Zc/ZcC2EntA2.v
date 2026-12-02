(* reloc14 22f6c1bcbb5e60c5e2e999162b29bcc3 *)
(* unit-d            (ZC on ASan, W1 block 1b1;          ): compress2 after __asan_stack_malloc_2 returned a fake
   frame NF (a0 <> 0), +0x80 .. the destLen shadow read (+0x184): s2 = s10 = NF, the frame header (magic [a1115],
   the descriptor AddrA.a_compress2_3 = "1 32 112 9 stream:24", pc = compress2), its 24 shadow bytes (f1 x4, the
   stream's 14 zero bytes, f3 x6), s9 = NF's shadow, s11 = destLen's shadow.           's ZIBA/IbEntA2.ib_ea1 at
   compress2's frame. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(*               speed (            , statements unchanged): E1.SymEx2F.symexF word for word, but each of its six assert
   branches is left OPEN (idtac) and closed afterwards by one sentence per branch (sxF_* below = the branch tactics word
   for word), last goal first: `symexF_open .. . 6: sxF_acc. 5: sxF_sok. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.`
   (the open-assert split of                      ; no engine change). *)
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
Local Ltac sxF_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sxF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_vb := cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sxF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sxF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_sok_pre :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end.
Local Ltac sxF_sok_one := try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sxF_acc := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac sxF_acc_pre := unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn.

(* zlib 1.4 (      ,           ): compress2_z after __asan_stack_malloc_2, +0x80 .. +0x170 ([a1115] .. [a1115]). Against
   the 1.3.1 segment: the first store is sd s10,48(s1) (NF parked at FA + 48; FA = s1 is a new premise and FA + 48 a
   new written range); the descriptor is AddrA.a_compress2_z_3 ("1 32 112 9 stream:26") and the pc cell
   f_compress2_z; the shadow base comes in s11 (x27), not s8; and 1.4's two argument checks sit between the shadow
   writes and the destLen shadow address: beqz s3 (destLen = NULL) and snez s4 / seqz s6 / and / bnez (sourceLen > 0
   with source = NULL), both not taken under 0 < dlc and 0 < src (new premises, with s6 = src and s4 = sl). *)
Definition pcz_c2a1 : Z := (addr! (AddrA.f_compress2_z + 0x170)).
(** NF's shadow base, as the walk computes it *)
Definition zfsh (NF : Z) : Z := NF / 2 ^ 3 + 2147450880.

Ltac zc_side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
(* agree_out over a chain whose every write lies in the list *)
Ltac zc_agree :=
  intros x Hx; cbn [in_franges] in Hx; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition c2A1_C : cfg := CFG [] [] [] [pcz_c2a1] [].

(** A1: s2 = s10 = NF, the header, the shadow, s9 / s11 *)
Lemma c2_ea1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF dlc FA src sl : Z),
  getr R 10 = zw NF -> getr R 27 = zw SHB -> getr R 19 = zw dlc ->
  getr R 9 = zw FA -> getr R 22 = zw src -> getr R 20 = zw sl ->
  AddrA.img_hi <= NF -> NF + 192 <= 2 ^ 47 -> NF mod 32 = 0 -> 0 < dlc < 2 ^ 47 ->
  AddrA.img_hi <= FA -> FA + 56 <= 2 ^ 47 -> 0 < src < 2 ^ 47 -> 0 <= sl < 2 ^ 47 ->
  (zfsh NF + 24 <= NF \/ NF + 192 <= zfsh NF) ->
  (FA + 56 <= NF \/ NF + 24 <= FA + 48) -> (FA + 56 <= zfsh NF \/ zfsh NF + 24 <= FA + 48) ->
  (forall x : word, NF <= bv_unsigned x < NF + 24 -> M x <> None) ->
  (forall x : word, zfsh NF <= bv_unsigned x < zfsh NF + 24 -> M x <> None) ->
  (forall x : word, FA + 48 <= bv_unsigned x < FA + 56 -> M x <> None) ->
  rng RNG NF 24 -> rng RNG (zfsh NF) 24 -> rng RNG (FA + 48) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_c2ret0) M s6a_rom) (mkst R' (zw pcz_c2a1) M' s6a_rom)
    /\ getr R' 18 = zw NF /\ getr R' 26 = zw NF /\ getr R' 25 = zw (zfsh NF) /\ getr R' 27 = zw (dlc / 2 ^ 3 + 2147450880)
    /\ (forall q, reg_in q [10; 11; 12; 13; 18; 25; 26; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' NF 8 1102416563 (* the ASan frame magic, ASpFrame.A_TR_MAGIC; the same Z term as the hex form *)
    /\ cell s6a_segs M' (NF + 8) 8 AddrA.a_compress2_z_3
    /\ cell s6a_segs M' (NF + 16) 8 AddrA.f_compress2_z
    /\ cell s6a_segs M' (FA + 48) 8 NF
    /\ (forall i, 4 <= i < 18 -> cell s6a_segs M' (zfsh NF + i) 1 0)
    /\ agree_out [(NF, 24); (zfsh NF, 24); (FA + 48, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R NF dlc FA src sl H10 H27 H19 H9 H22 H20 HNF HNF2 HNF3 Hdlc HFA HFA2 Hsrc Hsl DNS DFN DFS WN WS WFA Rn Rns Rfa.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold zfsh, SHB in *.
  assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcz_c2ret0, pcz_c2a1. symex_pc_lit.
  symexF_open s6a_segs c2A1_C 80%nat [true; false; false] (@nil (option expr))
    [(10, EVar 32%nat); (27, ELit 2147450880); (19, EVar 33%nat); (9, EVar 34%nat); (22, EVar 35%nat); (20, EVar 36%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 47)]
    NoRegions [NF; dlc; FA; src; sl] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_compress2_z + 0x80))) M s6a_rom) R' HR Hfr Hms.
  6: sxF_acc_pre. 33: try symexF_acc. 32: try symexF_acc. 31: try symexF_acc. 30: try symexF_acc. 29: try symexF_acc.
  28: try symexF_acc. 27: try symexF_acc. 26: try symexF_acc. 25: try symexF_acc. 24: try symexF_acc.
  23: try symexF_acc. 22: try symexF_acc. 21: try symexF_acc. 20: try symexF_acc. 19: try symexF_acc.
  18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc. 15: try symexF_acc. 14: try symexF_acc.
  13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc. 9: try symexF_acc.
  8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sxF_sok_pre. 35: sxF_sok_one. 34: sxF_sok_one.
  33: sxF_sok_one. 32: sxF_sok_one. 31: sxF_sok_one. 30: sxF_sok_one. 29: sxF_sok_one. 28: sxF_sok_one.
  27: sxF_sok_one. 26: sxF_sok_one. 25: sxF_sok_one. 24: sxF_sok_one. 23: sxF_sok_one. 22: sxF_sok_one.
  21: sxF_sok_one. 20: sxF_sok_one. 19: sxF_sok_one. 18: sxF_sok_one. 17: sxF_sok_one. 16: sxF_sok_one.
  15: sxF_sok_one. 14: sxF_sok_one. 13: sxF_sok_one. 12: sxF_sok_one. 11: sxF_sok_one. 10: sxF_sok_one.
  9: sxF_sok_one. 8: sxF_sok_one. 7: sxF_sok_one. 6: sxF_sok_one. 5: sxF_sok_one. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins.
  1: sxF_sc.
  all: try zc_side.
  (* zlib 1.4: the source check's condition (seqz source AND snez sourceLen) is 0 because source <> 0 *)
  all: try (lazymatch goal with |- Z.land _ _ = 0 => idtac end;
            replace (src <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-C2A1" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 4 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-C2A1" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split.
  { intros i Hi.
    assert (Ci : i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13
                 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17) by lia.
    (*                the 14 cases one sentence each (was one `repeat` sentence, 5.2 s u) *)
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|]. destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|]. destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|]. destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|]. destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|]. destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|]. destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    destruct Ci as [Ci|Ci]; [subst i; zc_cthru|].
    subst i; zc_cthru. }
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
