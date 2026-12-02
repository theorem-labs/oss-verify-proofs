(* reloc14 6aa28de7cd35c070744546f6f50d309c *)
(* unit-d            (ZC on ASan, W5): uncompress2's exit and result on the dsl ASan image (S = s7, FA = s1, len = s2,
   left = s11, the output pointer s4, sourceLen's shadow in s6, destLen in s3 with its shadow in s5):
   - u2_exit_dst (+0x428, s4 <> buf): *sourceLen -= len + avail_in, *destLen = total_out, s2 = err, inflateEnd(S);
   - u2_exit_buf (+0x428, s4 = buf): *sourceLen -= len + avail_in, left := 1 when total_out <> 0 and
     err = Z_BUF_ERROR, s2 = err, inflateEnd(S);
   - u2_rc (+0x48c .. +0x214): ZcU2LoopA2.u2_rcZ into a0. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA2 ZcU2EpiA ZcU2LoopA1 ZcU2LoopA2.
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

Local Tactic Notation "regs_out" ident(H) int_or_var(k) :=
  do k (split; [lazymatch goal with |- getr _ ?r = _ =>
                   let A := fresh "A" in symex_reg H (r : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | f_equal; repeat match goal with
                                           | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                                           | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
                                           end; lia
                         | apply bv_eq; vm_compute; reflexivity
                         | match goal with |- ?G => idtac "REG-U2EXIT" r G end; fail ]
                 end|]).
Local Ltac keep_out H := first [exact H | intros q Hq; apply H; eapply reg_in_sub; [| exact Hq]; reflexivity].
(* left == -avail_out (mod 2^64) from left + avail_out = 0 (mod 2^64) *)
Local Ltac rc_lf_close :=
  match goal with
  | E : (?l + ?a) mod 2 ^ 64 = 0 |- ?l = (0 - ?a) mod 2 ^ 64 =>
      let DM := fresh "DM" in let Q := fresh "Q" in
      pose proof (Z.div_mod (l + a) (2 ^ 64) ltac:(lia)) as DM; rewrite E, Z.add_0_r in DM;
      assert (Q : (l + a) / 2 ^ 64 = 0 \/ (l + a) / 2 ^ 64 = 1) by (Z.div_mod_to_equations; lia);
      destruct Q as [Q|Q]; rewrite Q in DM;
      [ assert (l = 0 /\ a = 0) as [-> ->] by lia; reflexivity
      | apply Z.mod_unique_pos with (q := -1); lia ]
  end.
Local Ltac rc_lf_neq :=
  match goal with
  | E : (?l + ?a) mod 2 ^ 64 <> 0 |- ?l <> (0 - ?a) mod 2 ^ 64 =>
      let H := fresh "H" in
      intros H; apply E; rewrite H, Zplus_mod_idemp_l, Z.sub_0_l, Z.add_opp_diag_l; reflexivity
  end.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* zlib 1.4 (      ,           ): RE-CUT for uncompress2_z's exit ([a1115] = +0x3fc) and rc ([a1115] = +0x448).
   1.4 has ONE exit (no one-byte buffer): sourceLen's shadow byte, s5 = err, len += avail_in, *sourceLen -= len,
   destLen's shadow byte through the address parked at FA + 8, *destLen -= left + avail_out through the cell parked
   at FA + 16, inflateEnd(S). Registers: s5 (x21) = sourceLen's shadow address, then err; s4 (x20) = sourceLen's
   cell; s11 (x27) = len; s3 (x19) = left; s7 = the stream; s1 = FA. The rc after inflateEnd is 1.4's:
   Z_NEED_DICT -> Z_DATA_ERROR, Z_STREAM_END -> Z_OK, Z_BUF_ERROR with len = 0 -> Z_DATA_ERROR, else err ([u2_rcZ14];
   the 1.3.1 rule tested left + avail_out). The 1.3.1 lemmas u2_exit_dst / u2_exit_buf / u2_rc stay below as
   commented-out text. *)
Definition u2_rcZ14 (ev ln : Z) : Z :=
  if ev =? 2 then 2 ^ 64 - 3
  else if ev =? 1 then 0
  else if (ev =? 2 ^ 64 - 5) && (ln =? 0) then 2 ^ 64 - 3
  else ev.

Lemma u2_exit : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                       (S FA sl dlc lf ev ln ai sl0 ao dl0 : Z),
  getr R 21 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw sl ->
  getr R 27 = zw ln -> getr R 19 = zw lf -> getr R 10 = zw ev ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> AddrA.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
  dlc mod 8 = 0 -> 0 <= lf < 2 ^ 64 -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 -> 0 <= ao < 2 ^ 32 -> 0 <= dl0 < 2 ^ 64 -> ln + ai < 2 ^ 64 ->
  (sl + 8 <= dlc \/ dlc + 8 <= sl) -> (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) ->
  amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M sl 8 sl0 ->
  cell s6a_segs M (S + 32) 4 ao -> cell s6a_segs M (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880) ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (FA + 16) 8 dlc -> cell s6a_segs M dlc 8 dl0 ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (S + 32) 4 -> rng RNG (FA + 8) 16 ->
  rng RNG sl 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG dlc 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 21 = zw ev /\ getr R' 27 = zw (ln + ai)
    /\ (forall q, reg_in q [1; 10; 11; 12; 21; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai)) /\ cell s6a_segs M' dlc 8 (dl0 - (lf + ao))
    /\ agree_out [(sl, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl dlc lf ev ln ai sl0 ao dl0 H21 H23 H9 H20 H27 H19 H10 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hd Hd2 Hd8 Hlf Hev Hln Hai Hsl0 Hao Hdl0 Hla DSD DSS DSF SAM CSs Cai Csl Cao Cf8 CSd Cf16 Cdl Ws Wd
    Rss Rai Rao Rf Rs Rds Rd.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  symexF_open s6a_segs u2E_C 30%nat [false; false]
    [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EAdd (EShr (EVar 35%nat) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 42%nat)]
    [(21, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 34%nat);
     (27, EVar 38%nat); (19, EVar 36%nat); (10, EVar 37%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 32); (42%nat, 2 ^ 64)]
    NoRegions [S; FA; sl; dlc; lf; ev; ln; ai; sl0; ao; dl0] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x3fc))) M s6a_rom) R' HR Hfr Hms.
  6: sxF_acc_pre. 15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
  10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sxF_sok_pre.
  12: sxF_sok_one. 11: sxF_sok_one. 10: sxF_sok_one. 9: sxF_sok_one. 8: sxF_sok_one. 7: sxF_sok_one. 6: sxF_sok_one.
  5: sxF_sok_one. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
            [eassumption | lia | first [reflexivity | lia]]).
  all: try (apply Z.eqb_neq; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2EXIT14" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** after inflateEnd (zlib 1.4): a0 = u2_rcZ14 err len, to the epilogue *)
Lemma u2_rc14 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (ev ln : Z),
  getr R 21 = zw ev -> getr R 27 = zw ln -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ier) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ getr R' 10 = zw (u2_rcZ14 ev ln)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R ev ln H21 H27 Hev Hln.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2ier, pcz_u2rel. symex_pc_lit.
  unfold u2_rcZ14.
  destruct (Z.eq_dec ev 2) as [E2|E2]; [|destruct (Z.eq_dec ev 1) as [E1|E1];
    [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5];
      [destruct (Z.eq_dec ln 0) as [EZ|EZ]|]]].
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [true] (@nil (option expr))
      [(21, ELit 2); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-2" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [false; true] (@nil (option expr))
      [(21, ELit 1); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-1" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev. subst ln.
    symexF s6a_segs u2R_C 16%nat [false; false; false; false] (@nil (option expr))
      [(21, ELit (2 ^ 64 - 5)); (27, ELit 0)] (@nil (nat * Z))
      NoRegions (@nil Z) NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-5Z" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; true] (@nil (option expr))
      [(21, ELit (2 ^ 64 - 5)); (27, EVar 32%nat)] [(32%nat, 2 ^ 64)]
      NoRegions [ln] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (apply Z.eqb_neq; lia).
    all: try (rewrite bv_eqb_lit0_ne; lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-5N" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ln =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
    regs_out HR 1. keep_out Hfr.
  - symexF s6a_segs u2R_C 12%nat [false; false; true] (@nil (option expr))
      [(21, EVar 34%nat); (27, EVar 32%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
      NoRegions [ln; 0; ev] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x448))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2RC14-E" G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ev =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2).
    replace (ev =? 1) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ev =? 2 ^ 64 - 5) with false by (symmetry; apply Z.eqb_neq; exact E5).
    regs_out HR 1. keep_out Hfr.
Qed.

(* ---- zlib 1.4 (      ): from here to End FXG the 1.3.1 lemmas, kept as commented-out text (their code is gone) ----
(** the exit, s4 <> buf: *sourceLen -= len + avail_in, *destLen = total_out, inflateEnd(S) *)
Lemma u2_exit_dst : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                           (S FA sl dlc o buf ev ln ai sl0 tot : Z),
  getr R 22 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw o ->
  getr R 18 = zw ln -> getr R 21 = zw (dlc / 2 ^ 3 + 2147450880) -> getr R 19 = zw dlc -> getr R 10 = zw ev ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 -> AddrA.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 ->
  dlc mod 8 = 0 -> 0 <= o < 2 ^ 64 -> 0 <= buf < 2 ^ 64 -> o <> buf -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 ->
  0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 -> 0 <= tot < 2 ^ 64 ->
  (sl + 8 <= dlc \/ dlc + 8 <= sl) -> (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) ->
  amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M (FA + 16) 8 sl ->
  cell s6a_segs M sl 8 sl0 -> cell s6a_segs M (S + 40) 8 tot -> cell s6a_segs M (FA + 8) 8 buf ->
  cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  (forall x : word, dlc <= bv_unsigned x < dlc + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (FA + 8) 16 -> rng RNG sl 8 ->
  rng RNG (S + 40) 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG dlc 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 18 = zw ev
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai)) /\ cell s6a_segs M' dlc 8 tot
    /\ agree_out [(sl, 8); (dlc, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl dlc o buf ev ln ai sl0 tot H22 H23 H9 H20 H18 H21 H19 H10 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hd Hd2 Hd8 Ho Hb Hob Hev Hln Hai Hsl0 Htot DSD DSS DSF SAM CSs Cai Cfs Csl Ctot Cbuf CSd Ws Wd
    Rss Rai Rf Rs Rt Rds Rd.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  symexF s6a_segs u2E_C 30%nat [false; false; false]
    [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (EVar 42%nat); RVal (ELit 0)]
    [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
     (18, EVar 38%nat); (21, EAdd (EShr (EVar 35%nat) 3) (ELit 2147450880)); (19, EVar 35%nat); (10, EVar 37%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64)]
    NoRegions [S; FA; sl; dlc; o; ev; ln; ai; sl0; tot; buf] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
            [eassumption | lia | first [reflexivity | lia]]).
  all: try (apply Z.eqb_neq; lia).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "            " G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  regs_out HR 3. split; [keep_out Hfr|]. clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** the exit, s4 = buf: *sourceLen -= len + avail_in, left := 1 on (total_out <> 0 && err = Z_BUF_ERROR),
    inflateEnd(S) *)
Lemma u2_exit_buf : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                           (S FA sl buf ev ln ai sl0 tot lf : Z),
  getr R 22 = zw (sl / 2 ^ 3 + 2147450880) -> getr R 23 = zw S -> getr R 9 = zw FA -> getr R 20 = zw buf ->
  getr R 18 = zw ln -> getr R 10 = zw ev -> getr R 27 = zw lf ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 -> HIGHMEM_LO <= FA -> FA + 32 <= 2 ^ 47 ->
  AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 -> sl mod 8 = 0 ->
  0 <= buf < 2 ^ 64 -> 0 <= ev < 2 ^ 64 -> 0 <= ln < 2 ^ 64 -> 0 <= ai < 2 ^ 32 -> 0 <= sl0 < 2 ^ 64 ->
  0 <= tot < 2 ^ 64 -> 0 <= lf < 2 ^ 64 ->
  (sl + 8 <= S + 8 \/ S + 48 <= sl) -> (sl + 8 <= FA + 8 \/ FA + 24 <= sl) -> amem_rng sl 8 ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (S + 8) 4 ai -> cell s6a_segs M (FA + 16) 8 sl ->
  cell s6a_segs M sl 8 sl0 -> cell s6a_segs M (S + 40) 8 tot -> cell s6a_segs M (FA + 8) 8 buf ->
  (forall x : word, sl <= bv_unsigned x < sl + 8 -> M x <> None) ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (S + 8) 4 -> rng RNG (FA + 8) 16 -> rng RNG sl 8 ->
  rng RNG (S + 40) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2exit) M s6a_rom) (mkst R' (zw pcz_iend) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ier /\ getr R' 10 = zw S /\ getr R' 18 = zw ev
    /\ getr R' 27 = zw (if (tot =? 0) || negb (ev =? 2 ^ 64 - 5) then lf else 1)
    /\ (forall q, reg_in q [1; 10; 11; 12; 13; 18; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' sl 8 (sl0 - (ln + ai))
    /\ agree_out [(sl, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R S FA sl buf ev ln ai sl0 tot lf H22 H23 H9 H20 H18 H10 H27 HS HS2 HS8 HFA HFA2
    Hs Hs2 Hs8 Hb Hev Hln Hai Hsl0 Htot Hlf DSS DSF SAM CSs Cai Cfs Csl Ctot Cbuf Ws Rss Rai Rf Rs Rt.
  unfold amem_rng, SHB, HIGHMEM_LO in SAM.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO in HFA.
  unfold pcz_u2exit, pcz_iend. symex_pc_lit.
  destruct (Z.eq_dec tot 0) as [T0|T0]; [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5]].
  - subst tot.
    symexF s6a_segs u2E_C 30%nat [false; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, EVar 37%nat); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; 0; buf; ev; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - subst ev.
    symexF s6a_segs u2E_C 30%nat [false; true; false]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, ELit (2 ^ 64 - 5)); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; tot; buf; 0; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: try (destruct (Z.ltb_spec 0 tot); [discriminate | lia]).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    replace ((tot =? 0) || negb (2 ^ 64 - 5 =? 2 ^ 64 - 5)) with false
      by (symmetry; apply orb_false_intro; [apply Z.eqb_neq; exact T0| rewrite Z.eqb_refl; reflexivity]).
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
  - symexF s6a_segs u2E_C 30%nat [false; true; true]
      [RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 34%nat); RVal (EVar 40%nat); RVal (EVar 35%nat);
       RVal (EVar 36%nat)]
      [(22, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880)); (23, EVar 32%nat); (9, EVar 33%nat); (20, EVar 36%nat);
       (18, EVar 38%nat); (10, EVar 37%nat); (27, EVar 41%nat)]
      [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 47); (35%nat, 2 ^ 64); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64);
       (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64)]
      NoRegions [S; FA; sl; tot; buf; ev; ln; ai; sl0; lf] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x428))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (rewrite Z.pow_0_r, Z.mod_1_r; reflexivity).
    all: try (first [eapply zc_cell_read8 | eapply zc_cell_read4 | eapply zc_cell_read1];
              [eassumption | lia | first [reflexivity | lia]]).
    all: try (replace ((ev + 5) mod 2 ^ 64 <? 1) with false; [reflexivity|]; symmetry; apply Z.ltb_ge;
              destruct (Z.lt_ge_cases (ev + 5) (2 ^ 64)) as [Hl|Hl]; [rewrite Z.mod_small by lia; lia|];
              replace ((ev + 5) mod 2 ^ 64) with (ev + 5 - 2 ^ 64); [lia|];
              apply Z.mod_unique_pos with (q := 1); lia).
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "             " G end.
    exists R'. eexists. split; [symex_pc_lit; exact Hms|].
    replace ((tot =? 0) || negb (ev =? 2 ^ 64 - 5)) with true
      by (symmetry; apply orb_true_intro; right; apply negb_true_iff, Z.eqb_neq; exact E5).
    regs_out HR 4. split; [keep_out Hfr|]. clear HR Hfr.
    split; [zc_cthru|]. split; [zc_agree|].
    intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** after inflateEnd: a0 = u2_rcZ err left avail_out, to the epilogue *)
Lemma u2_rc : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (S ev lf ao : Z),
  getr R 18 = zw ev -> getr R 27 = zw lf -> getr R 23 = zw S ->
  AddrA.img_hi <= S -> S + 112 <= 2 ^ 47 -> S mod 8 = 0 ->
  0 <= ev < 2 ^ 64 -> 0 <= lf < 2 ^ 64 -> 0 <= ao < 2 ^ 32 ->
  cell s6a_segs M (S + 32) 4 ao -> rng RNG (S + 32) 4 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ier) M s6a_rom) (mkst R' (zw pcz_u2rel) M s6a_rom)
    /\ getr R' 10 = zw (u2_rcZ ev lf ao)
    /\ (forall q, reg_in q [10; 11]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R S ev lf ao H18 H27 H23 HS HS2 HS8 Hev Hlf Hao CO Rs.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  unfold pcz_u2ier, pcz_u2rel. symex_pc_lit.
  unfold u2_rcZ.
  destruct (Z.eq_dec ev 2) as [E2|E2]; [|destruct (Z.eq_dec ev 1) as [E1|E1];
    [|destruct (Z.eq_dec ev (2 ^ 64 - 5)) as [E5|E5];
      [destruct (Z.eq_dec ((lf + ao) mod 2 ^ 64) 0) as [EZ|EZ]|]]].
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [true] (@nil (option expr))
      [(18, ELit 2); (27, EVar 32%nat); (23, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47)]
      NoRegions [lf; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 12%nat [false; true] (@nil (option expr))
      [(18, ELit 1); (27, EVar 32%nat); (23, EVar 33%nat)] [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47)]
      NoRegions [lf; S] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; true] [RVal (EVar 34%nat)]
      [(18, ELit (2 ^ 64 - 5)); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 32)]
      NoRegions [lf; S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (first [eapply zc_cell_read4]; [eassumption | lia | first [reflexivity | lia]]).
    all: try rc_lf_close.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "           " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    rewrite EZ. regs_out HR 1. keep_out Hfr.
  - subst ev.
    symexF s6a_segs u2R_C 16%nat [false; false; false; false] [RVal (EVar 34%nat)]
      [(18, ELit (2 ^ 64 - 5)); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 32)]
      NoRegions [lf; S; ao] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: try (first [eapply zc_cell_read4]; [eassumption | lia | first [reflexivity | lia]]).
    all: try rc_lf_neq.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "           " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace ((lf + ao) mod 2 ^ 64 =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
    regs_out HR 1. keep_out Hfr.
  - symexF s6a_segs u2R_C 12%nat [false; false; true] (@nil (option expr))
      [(18, EVar 34%nat); (27, EVar 32%nat); (23, EVar 33%nat)]
      [(32%nat, 2 ^ 64); (33%nat, 2 ^ 47); (34%nat, 2 ^ 64)]
      NoRegions [lf; S; ev] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_uncompress2 + 0x48c))) M s6a_rom) R' HR Hfr Hms.
    all: try zc_side.
    all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "          " G end.
    exists R'. split; [symex_pc_lit; exact Hms|].
    replace (ev =? 2) with false by (symmetry; apply Z.eqb_neq; exact E2).
    replace (ev =? 1) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ev =? 2 ^ 64 - 5) with false by (symmetry; apply Z.eqb_neq; exact E5).
    regs_out HR 1. keep_out Hfr.
Qed.
---- end of the commented-out 1.3.1 text ---- *)
End FXG.
