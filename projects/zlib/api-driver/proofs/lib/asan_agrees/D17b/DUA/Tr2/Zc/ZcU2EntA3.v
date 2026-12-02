(* reloc14 8dccc38b2414301478aa2c3a28634806 *)
(* unit-d            (ZC on ASan, W5): uncompress2 from the sourceLen shadow read (+0x190) to inflateInit_'s call
   (+0x20c) on the dsl ASan image, the fake path. ZcC2EntA3's c2_ea2 / c2_ea3 at uncompress2's frame:
   - u2_ea2 (+0x190 .. __asan_memset's call, +0x1f8): the sourceLen and destLen checks, frame 48 := NF,
     left = *destLen (s11), frame 16 := sourceLen, len = *sourceLen (s2), frame 24 := NF, frame 8 := buf (NF + 176);
     when left <> 0: the destLen check again, dest in s4, *destLen := 0; when left = 0: left := 1, buf in s4; then
     s7 = the stream (NF + 32), next_in := source, avail_in := 0, memset's arguments (stream + 64, 0, 24);
   - u2_ea3 (+0x1fc .. inflateInit_'s call, +0x20c): its arguments (the stream, uncompr.c's version string, 112).
   NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcKitA ZcC2EntA2 ZcU2EntA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcC2EntA3.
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

(* zlib 1.4 (      ,           ): uncompress2_z from sourceLen's shadow read (+0x15c) to __asan_memset's call
   (+0x1bc, back +0x1c0), then to inflateInit_'s call (+0x1d0, back +0x1d4). u2_ea2 is RE-CUT for the 1.4 code, which
   has no one-byte buffer and does not write *destLen before inflateInit: ONE path (the 1.3.1 lemma split on
   dlen = 0); s11 = len, s3 = left = dlen, the frame words FA + 8 / + 16 / + 24 hold destLen's shadow address,
   destLen's cell and dest (1.3.1: buf, sourceLen's cell, NF); FA + 48 and *destLen are not written here; the
   source check needs 0 < src, the dest check 0 < dst. *)
Definition pcz_u2ms_ret : Z := (addr! (AddrA.f_uncompress2_z + 0x1c0)).
Definition pcz_iinit_ : Z := AddrA.f_inflateInit_.
Definition pcz_u2ii_ret : Z := (addr! (AddrA.f_uncompress2_z + 0x1d4)).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Definition u2A2_C : cfg := CFG [] [] [] [ZcC2EntA3.pcz_amset] [].
Definition u2A3_C : cfg := CFG [] [] [] [pcz_iinit_] [].

(** A2: the two checks, the frame's slots, left / len / s4, *destLen := 0 when left <> 0, the stream's cursors,
    memset's arguments *)
Lemma u2_ea2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
                      (FA NF sl dlc dst src slen dlen : Z),
  getr R 9 = zw FA -> getr R 25 = zw NF -> getr R 20 = zw sl -> getr R 21 = zw (sl / 2 ^ 3 + 2147450880) ->
  getr R 19 = zw dlc -> getr R 26 = zw SHB -> getr R 23 = zw dst -> getr R 22 = zw src ->
  HIGHMEM_LO <= FA -> FA + 56 <= 2 ^ 47 -> AddrA.img_hi <= NF -> NF + 192 <= 2 ^ 47 -> NF mod 32 = 0 ->
  AddrA.img_hi <= dlc -> dlc + 8 <= 2 ^ 47 -> dlc mod 8 = 0 -> AddrA.img_hi <= sl -> sl + 8 <= 2 ^ 47 ->
  sl mod 8 = 0 -> 0 < dst < 2 ^ 47 -> 0 < src < 2 ^ 47 -> 0 <= slen < 2 ^ 63 -> 0 <= dlen < 2 ^ 63 ->
  (FA + 56 <= dlc \/ dlc + 8 <= FA) -> (FA + 56 <= sl \/ sl + 8 <= FA) -> (sl + 8 <= dlc \/ dlc + 8 <= sl) ->
  (NF + 44 <= FA \/ FA + 56 <= NF) -> (NF + 44 <= dlc \/ dlc + 8 <= NF + 32) ->
  cell s6a_segs M (sl / 2 ^ 3 + 2147450880) 1 0 -> cell s6a_segs M (dlc / 2 ^ 3 + 2147450880) 1 0 ->
  cell s6a_segs M dlc 8 dlen -> cell s6a_segs M sl 8 slen ->
  (forall x : word, FA + 8 <= bv_unsigned x < FA + 56 -> M x <> None) ->
  (forall x : word, NF + 32 <= bv_unsigned x < NF + 44 -> M x <> None) ->
  rng RNG FA 56 -> rng RNG dlc 8 -> rng RNG (dlc / 2 ^ 3 + 2147450880) 1 -> rng RNG sl 8 ->
  rng RNG (sl / 2 ^ 3 + 2147450880) 1 -> rng RNG (NF + 32) 12 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcz_u2a1) M s6a_rom) (mkst R' (zw ZcC2EntA3.pcz_amset) M' s6a_rom)
    /\ getr R' 1 = zw pcz_u2ms_ret /\ getr R' 10 = zw (NF + 32 + 64) /\ getr R' 11 = zw 0 /\ getr R' 12 = zw 24
    /\ getr R' 27 = zw slen /\ getr R' 19 = zw dlen /\ getr R' 23 = zw (NF + 32)
    /\ (forall q, reg_in q [1; 10; 11; 12; 19; 23; 27]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 8) 8 (dlc / 2 ^ 3 + 2147450880) /\ cell s6a_segs M' (FA + 16) 8 dlc
    /\ cell s6a_segs M' (FA + 24) 8 dst
    /\ cell s6a_segs M' (NF + 32) 8 src /\ cell s6a_segs M' (NF + 40) 4 0
    /\ agree_out [(FA + 8, 24); (NF + 32, 12)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA NF sl dlc dst src slen dlen H9 H25 H20 H21 H19 H26 H23 H22 HFA HFA2 HNF HNF2 HNF3 Hd Hd2 Hd8
    Hs Hs2 Hs8 Hdst Hsrc Hsl Hdl DFd DFs Dsd DNF DNd CSs CSd Cd Cs WF WN Rf Rd Rds Rs Rss Rn.
  let eiw := eval vm_compute in (AddrA.d___asan_option_detect_stack_use_after_return + 68) in assert (Ei : eiw < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  assert (DS : 0 <= dlc / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  assert (SS : 0 <= sl / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold HIGHMEM_LO, SHB in *.
  unfold pcz_u2a1, ZcC2EntA3.pcz_amset. symex_pc_lit.
  (* zlib 1.4 (      ): one path. Branches: sourceLen's shadow byte 0 (false), destLen's cell non-NULL (false), the
     source check (false), destLen's shadow byte 0 (false), dest non-NULL (true). Reads: the two shadow bytes (0), then
     *sourceLen (var 39) between them and *destLen (var 38) after them. *)
  symexF_open s6a_segs u2A2_C 60%nat [false; false; false; false; true]
    [RVal (ELit 0); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 38%nat)]
    [(9, EVar 32%nat); (25, EVar 33%nat); (20, EVar 34%nat); (21, EAdd (EShr (EVar 34%nat) 3) (ELit 2147450880));
     (19, EVar 35%nat); (26, ELit 2147450880); (23, EVar 36%nat); (22, EVar 37%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 47); (37%nat, 2 ^ 47);
     (38%nat, 2 ^ 63); (39%nat, 2 ^ 63)]
    NoRegions [FA; NF; sl; dlc; dst; src; dlen; slen] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x15c))) M s6a_rom) R' HR Hfr Hms.
  6: sxF_acc_pre. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc. 10: try symexF_acc.
  9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc. 5: sxF_sok_pre. 15: sxF_sok_one.
  14: sxF_sok_one. 13: sxF_sok_one. 12: sxF_sok_one. 11: sxF_sok_one. 10: sxF_sok_one. 9: sxF_sok_one.
  8: sxF_sok_one. 7: sxF_sok_one. 6: sxF_sok_one. 5: sxF_sok_one. 4: sxF_fb. 3: sxF_vb. 2: sxF_pins. 1: sxF_sc.
  all: try zc_side.
  all: try (first [eapply zc_cell_read8 | eapply zc_cell_read1]; [eassumption | lia | first [reflexivity | lia]]).
  all: try (rewrite bv_eqb_lit0_ne; lia).
  all: try (lazymatch goal with |- Z.land _ _ = 0 => idtac end;
            replace (src <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2A2" G end.
  exists R'. eexists. split; [symex_pc_lit; exact Hms|].
  do 7 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-U2A2" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|]. split; [zc_cthru|].
  split; [zc_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.

(** A3: inflateInit_'s arguments: the stream, uncompr.c's version string, 112 *)
Lemma u2_ea3 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (NF : Z),
  getr R 23 = zw (NF + 32) -> 0 <= NF + 32 < 2 ^ 47 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw pcz_u2ms_ret) M s6a_rom) (mkst R' (zw pcz_iinit_) M s6a_rom)
    /\ getr R' 1 = zw pcz_u2ii_ret /\ getr R' 10 = zw (NF + 32)
    /\ getr R' 11 = zw AddrA.d_uncompr____str /\ getr R' 12 = zw 112
    /\ (forall q, reg_in q [1; 10; 11; 12]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R NF H23 HNF.
  unfold pcz_u2ms_ret, pcz_iinit_. symex_pc_lit.
  symexF s6a_segs u2A3_C 20%nat (@nil bool) (@nil (option expr))
    [(23, EVar 32%nat)] [(32%nat, 2 ^ 47)]
    NoRegions [NF + 32] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_uncompress2_z + 0x1c0))) M s6a_rom) R' HR Hfr Hms.
  all: try zc_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-U2A3" G end.
  exists R'. split; [symex_pc_lit; exact Hms|].
  do 4 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | apply zw_u
                         | match goal with |- ?G => idtac "REG-U2A3" k G end; fail ]
                 end|]).
  first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Qed.
End FXG.
