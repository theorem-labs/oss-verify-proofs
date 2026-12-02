(*         (Part D, unit E, E3,           ; SHARED-SITES row "read_buf contract (standalone)"): read_buf(strm, buf, size)
   on the dsl image (D6U, set 15) as a DI-level call kit for any frame with FR + 176 <= K (read_buf's 48 bytes and
   adler32's 128 below them), the FlushPend6u pattern. Blocks: [rb_a] (entry: the frame, len = min(avail_in, size),
   avail_in -= len, on to memcpy or to +0xd0 when len = 0), [rb_b] (+0x60: wrap 1 -> adler32, wrap not in {1, 2} ->
   +0xac), [rb_c] (+0x94: strm->adler := adler32's value), [rb_d] (+0xac: next_in += len, total_in += len), [rb_e]
   (+0xd0: the epilogue, a0 = len).
           (E14c,           ): and wrap 2. [rb_b] also takes `beq wrap, 2` (+0x78) to crc32 (+0x98: a0 := strm->adler,
   a1 := buf, a2 := len, ra := +0xa8), [rb_crc] is that call (Crc6u.crc32_run6u_rl from the DKH's rom_local6u,       
     ; crc32_z's 112 bytes below read_buf's 48), [rb_c2] the store at +0xa8 (strm->adler := crc32's value). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl AdlerModel DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  DeflBlkApi6u DeflKit6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflSlow6u_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Crc6u.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* stops: memcpy, adler32, crc32, the returns from memcpy (+0x60) and adler32 (+0x94), the shared tail (+0xac), the
   epilogue (+0xd0) and the UBSan trap (+0xf0) *)
Definition rbC : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [AddrU.f_memcpy; AddrU.f_adler32; AddrU.f_crc32; (addr! (AddrU.f_read_buf + 0x60)); (addr! (AddrU.f_read_buf + 0x94));
       (addr! (AddrU.f_read_buf + 0xac)); (addr! (AddrU.f_read_buf + 0xd0)); (addr! (AddrU.f_read_buf + 0xf0))] [].

(* the bytes read_buf moves: len = min(avail_in, size) *)
Definition rb_n (X : deflate_state) (size : Z) : Z :=
  if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X).

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp K FR.
Hypothesis HK176 : FR + 176 <= K.
Hypothesis HFR0 : 0 < FR.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp K FR).
Local Abbreviation DI_eqst := (DeflKit6u.DI_eqst ROM mem S p zp ds sp K FR).

Let HL : ZRH6u K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac u64c :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia
                    | u64c ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia] ].

Definition rVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63)].

(*      (             , the open-assert method of          's Ifw1          /            , copied text-local): symex_open =
   E1/SymEx2Tac.symex word for word, except that its five side-condition asserts (scs, pins, vb, fb, sok) are left OPEN as goals
   1-5; the main branch (symex_sound, R HR Hfr Hms) is finished in the same sentence. ob_sc .. ob_sok are the tactics symex runs
   in those branches, word for word, each followed by this text's run-wrapper tail on its leftovers. A run sentence over a *_open
   wrapper is followed by `5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.` (last goal first). The engine is unchanged. *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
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
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (rVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs rbC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac ob_tail := match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac ob_sc :=
  (unfold scs_denot;
   repeat first [ apply Forall_nil | apply Forall_cons ];
   symex_cbn; symex_auto); ob_tail.
Local Ltac ob_pins :=
  (cbn [pins_ok];
   repeat match goal with
          | |- context [reg_of_nat (Z.to_nat ?z)] =>
              let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
              change (reg_of_nat (Z.to_nat z)) with n
          end;
   symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
Local Ltac ob_vb :=
  (cbn [vb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto); ob_tail.
(* ob_fbq: this text's context-free closer of the frame-value bound goals (the last alternative of its side_closer, which
   closes them in the original after every lia has failed over the whole context), tried first (           's ob_fbq) *)
Local Ltac ob_fbq := intros; first [apply Z.mod_pos_bound; lia | lia].
Local Ltac ob_fb :=
  (cbn [fb_goals]; symex_cbn;
   repeat match goal with |- _ /\ _ => split end; try exact I;
   try solve [ob_fbq];
   try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto); ob_tail.
Local Ltac ob_sok :=
  (cbn [rg_goals];
   repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
   unfold rg_goal; cbn [fst snd]; symex_cbn;
   repeat match goal with
          | |- context [Z.to_nat ?e] =>
              let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
          end;
   try (split; [lia|]); try (split; [lia|]); symex_auto); ob_tail.
Local Ltac run_gen_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (rVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_open s6u_segs rbC fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end.
Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in let Zi := fresh "Zi" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & Zi & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MZm := fresh "MZm" in let MOm := fresh "MOm" in let T := fresh "T" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MOm; cbv beta in MOm; clear T;
  let US8 := fresh "US8" in let US1 := fresh "US1" in let UST1 := fresh "UST1" in let UST8 := fresh "UST8" in
  let UPB1 := fresh "UPB1" in let UO := fresh "UO" in let UI := fresh "UI" in let HKF := fresh "HKF" in
  pose proof (zrh_S8 _ _ _ _ _ _ _ HL) as US8; pose proof (zrh_S1 _ _ _ _ _ _ _ HL) as US1;
  pose proof (zrh_strm1 _ _ _ _ _ _ _ HL) as UST1; pose proof (zrh_strm8 _ _ _ _ _ _ _ HL) as UST8;
  pose proof (zrh_PB1 _ _ _ _ _ _ _ HL) as UPB1; pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO; pose proof (zrh_I _ _ _ _ _ _ _ HL) as UI;
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Local Ltac di_frames HDI M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      di_frames HDI M1;
      lazymatch goal with
      | H1 : DeflKit6u.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
          let H2 := fresh "HDI" in
          pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2;
          clear H1
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac zs_cell Zs lem C := pose proof (lem s6u_segs _ _ _ _ _ Zs) as C.
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflBlkApi6u.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

(* ------------------------------------------------------------------ *)
(* read_buf's saved registers and its register invariant              *)
(* ------------------------------------------------------------------ *)

Definition RBS (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6u_segs m (SP + -8) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6u_segs m (SP + -16) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6u_segs m (SP + -24) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6u_segs m (SP + -32) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6u_segs m (SP + -40) 8 (bv_unsigned (getr regs0 19)).

(* s0 = strm, s1 = len, s3 = buf, sp = SP - 48 *)
Definition RBREGS (R : bvmap 5 word) (buf len : Z) : Prop :=
  getr R 8 = zw strm /\ getr R 9 = zw len /\ getr R 19 = zw buf /\ getr R 2 = zw (SP - 48).

Definition RBPINS (buf len : Z) : list (Z * expr) :=
  [(8, EVar 34%nat); (9, ELit len); (19, ELit buf); (2, EAdd (EVar 33%nat) (ELit (-48)))].

(* ------------------------------------------------------------------ *)
(* entry: the frame, len, avail_in -= len, memcpy(buf, next_in, len) ret +0x60 (or +0xd0 when len = 0) *)
(* ------------------------------------------------------------------ *)

Lemma rb_a : forall regs m1 m X buf size,
  DI m1 m X -> getr regs 10 = zw strm -> getr regs 11 = zw buf -> getr regs 12 = zw size -> getr regs 2 = zw SP ->
  0 <= buf < 2 ^ 63 -> 0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom)
           (mkst R (if rb_n X size =? 0 then ((waddr! (AddrU.f_read_buf + 0xd0)) : word) else ((waddr! AddrU.f_memcpy) : word)) M s6u_rom)
    /\ DI m1 M (if rb_n X size =? 0 then X else set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - rb_n X size)))
    /\ RBS M regs /\ RBREGS R buf (rb_n X size)
    /\ (rb_n X size <> 0 ->
        getr R 18 = zw (rb_n X size) /\ getr R 10 = zw buf /\ getr R 11 = zw (INP + cs_next_in (ds_strm X))
        /\ getr R 12 = zw (rb_n X size) /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0x60)) : word))
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 12; 18; 19]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl. open_di HDI.
  zs_cell Zs (@zsl_avail_in) C8. zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n.
  pose proof (wf_ao _ HWF) as Wao. rewrite Ein in Hnl.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  apartF 0%nat 6%nat A06.
  unfold rb_n in *.
  Local Ltac ra_run dirs buf size X :=
    run_gen [(10, EVar 34%nat); (2, EVar 33%nat); (11, EVar 35%nat); (12, EVar 36%nat)] 30%nat dirs
      [RVal (EVar 37); RVal (EVar 38)] [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63)]
      [buf; size; cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X)].
Local Ltac ra_run_open dirs buf size X :=
    run_gen_open [(10, EVar 34%nat); (2, EVar 33%nat); (11, EVar 35%nat); (12, EVar 36%nat)] 30%nat dirs
      [RVal (EVar 37); RVal (EVar 38)] [(35%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 63)]
      [buf; size; cs_avail_in (ds_strm X); INP + cs_next_in (ds_strm X)].
  (* len = 0: only the frame stores *)
  Local Ltac ra_fin0 HDI Hms HR Hfr :=
    clear_aparts;
    di_frames HDI ltac:(lazymatch type of Hms with msteps _ _ (mkst _ _ ?M _) => M end);
    ex2; split; [exact Hms|]; split; [the_DI|];
    split; [unfold RBS; repeat split; frame_cells|];
    split; [unfold RBREGS; repeat split; reg1 HR Hfr|];
    split; [intros Hc; exfalso; lia | fr_weak Hfr].
  (* len <> 0: the frame stores, then avail_in -= len *)
  Local Ltac ra_fin1 HDI Hms HR Hfr X n :=
    rewrite ?DeflSlow6_2_free.le_bytes_sx32 in Hms; clear_aparts;
    lazymatch type of Hms with msteps _ _ (mkst _ _ (wbytes ?Mf _ (Z_to_le_bytes 4 ?v)) _) =>
      di_frames HDI Mf;
      lazymatch goal with H0 : DeflKit6u.DI _ _ _ _ _ _ _ _ _ _ Mf X |- _ =>
        let Zf := fresh "Zf" in pose proof H0 as (_ & (_ & _ & _ & Zf & _) & _);
        let H1 := fresh "HDIa" in
        pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH _ Mf X (cset_avail_in (ds_strm X) v)
                      8 4%nat v H0
                      (zsl_upd_avail_in s6u_segs Mf strm zp S (ds_strm X) v Zf ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                      ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as H1
      end
    end;
    let A := fresh "A06" in apartF 0%nat 6%nat A;
    ex2; split; [exact Hms|]; split; [eapply DI_eqst; [the_DI | f_equal; f_equal; lia]|];
    split; [unfold RBS; repeat split; frame_cells|];
    split; [unfold RBREGS; repeat split; reg1 HR Hfr|];
    split; [intros _; repeat split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) size) as [T1|T1].
  - replace (if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X)) with (cs_avail_in (ds_strm X)) in *
      by (destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [T2|T2].
    + ra_run_open [false; false; true; true] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin0 HDI Hms HR Hfr.
    + ra_run_open [false; false; true; false] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin1 HDI Hms HR Hfr X (cs_avail_in (ds_strm X)).
  - replace (if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X)) with size in *
      by (destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
    destruct (Z.eqb_spec size 0) as [T2|T2].
    + ra_run_open [false; false; false; true] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin0 HDI Hms HR Hfr.
    + ra_run_open [false; false; false; false] buf size X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. ra_fin1 HDI Hms HR Hfr X size.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x60 (memcpy returned): wrap = 1 -> adler32(strm->adler, buf, len) ret +0x94; wrap = 2 -> crc32(strm->adler, buf,
   len) ret +0xa8 (E14c); wrap = 0 -> +0xac *)
(* ------------------------------------------------------------------ *)

Definition rbb_pc (X : deflate_state) : word :=
  if ds_wrap X =? 1 then ((waddr! AddrU.f_adler32) : word)
  else if ds_wrap X =? 2 then ((waddr! AddrU.f_crc32) : word)
  else ((waddr! (AddrU.f_read_buf + 0xac)) : word).

Lemma rb_b : forall regs m1 m X buf len,
  DI m1 m X -> RBREGS regs buf len -> getr regs 18 = zw len -> 0 <= ds_wrap X <= 2 ->
  0 <= buf < 2 ^ 63 -> 0 < len < 2 ^ 31 -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R (rbb_pc X) m s6u_rom)
    /\ RBREGS R buf len /\ getr R 18 = zw len
    /\ (ds_wrap X = 1 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw len
        /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0x94)) : word))
    /\ (ds_wrap X = 2 ->
        getr R 10 = zw (cs_adler (ds_strm X)) /\ getr R 11 = zw buf /\ getr R 12 = zw len
        /\ getr R 1 = ((waddr! (AddrU.f_read_buf + 0xa8)) : word))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len HDI (P8 & P9 & P19 & P2) P18 Hw Hbuf Hlen Had. open_di HDI.
  zs_cell Zs (@zsl_state) C56. zs_cell Zs (@zsl_adler) C96. pose proof (ds6u_wrap _ _ _ _ Hsc) as C48.
  unfold rbb_pc.
  Local Ltac rbb_run dirs buf len X :=
    run_gen [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
      20%nat dirs [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 3); (38%nat, 2 ^ 64)]
      [len; buf; ds_wrap X; cs_adler (ds_strm X)].
Local Ltac rbb_run_open dirs buf len X :=
    run_gen_open [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
      20%nat dirs [RVal (EVar 32); RVal (EVar 37); RVal (EVar 38)]
      [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 3); (38%nat, 2 ^ 64)]
      [len; buf; ds_wrap X; cs_adler (ds_strm X)].
  Local Ltac rbb_fin Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [unfold RBREGS; repeat split; reg1 HR Hfr|];
    split; [reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr]|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_wrap X) 1) as [T|T]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [T2|T2]].
  - rbb_run_open [false; false; false; false] buf len X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. rbb_fin Hms HR Hfr.
  - rbb_run_open [false; false; true] buf len X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. rbb_fin Hms HR Hfr.
  - rbb_run_open [false; false; false; true] buf len X. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc. rbb_fin Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x94 (adler32 returned): strm->adler := a0; on to +0xac *)
(* ------------------------------------------------------------------ *)

Lemma rb_c : forall regs m1 m X buf len A,
  DI m1 m X -> RBREGS regs buf len -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x94)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xac)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6u_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len A HDI (P8 & P9 & P19 & P2) P10 HA. open_di HDI.
  run_gen_open [(8, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (10, EVar 35%nat)] 6%nat NoDirs NoReads
    [(35%nat, 2 ^ 64)] [A]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* E14c: +0xa8 (crc32 returned): strm->adler := a0; on to +0xac *)
Lemma rb_c2 : forall regs m1 m X buf len A,
  DI m1 m X -> RBREGS regs buf len -> getr regs 10 = zw A -> 0 <= A < 2 ^ 64 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xac)) : word) (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) s6u_rom)
    /\ DI m1 (wbytes m (zw (strm + 96)) (Z_to_le_bytes 8 A)) (set_strm X (cset_adler (ds_strm X) A))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r (@nil reg) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len A HDI (P8 & P9 & P19 & P2) P10 HA. open_di HDI.
  run_gen_open [(8, EVar 34%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (10, EVar 35%nat)] 4%nat NoDirs NoReads
    [(35%nat, 2 ^ 64)] [A]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|].
  split.
  { apply (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X _ 96 8%nat A HDI
             (zsl_upd_adler s6u_segs m strm zp S (ds_strm X) A Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      first [reflexivity | cbn; lia]. }
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0xac: next_in += len, total_in += len (UBSan's pointer checks on next_in); on to +0xd0 *)
(* ------------------------------------------------------------------ *)

Lemma ss_ss : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof. intros [] a b. reflexivity. Qed.

Definition rb_io (st : cstrm) (len : Z) : cstrm :=
  cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len)).

Lemma rb_d : forall regs m1 m X buf len,
  DI m1 m X -> RBREGS regs buf len -> getr regs 18 = zw len -> 0 < len < 2 ^ 31 -> 0 <= buf < 2 ^ 63 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  let M := wbytes (wbytes m (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm X) + len))))
                  (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm X) + len))) in
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xac)) : word) m s6u_rom)
           (mkst R ((waddr! (AddrU.f_read_buf + 0xd0)) : word) M s6u_rom)
    /\ DI m1 M (set_strm X (rb_io (ds_strm X) len))
    /\ RBREGS R buf len /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len HDI (P8 & P9 & P19 & P2) P18 Hlen Hbuf Hni Hnl Hti M. subst M. open_di HDI.
  zs_cell Zs (@zsl_next_in) C0n. rewrite Z.add_0_r in C0n. zs_cell Zs (@zsl_total_in) C16.
  rewrite Ein in Hnl.
  run_gen_open [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 36%nat); (2, EAdd (EVar 33%nat) (ELit (-48))); (18, EVar 35%nat)]
    20%nat [false; false; false] [RVal (EVar 37); RVal (EVar 38)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63); (38%nat, 2 ^ 64)]
    [len; buf; INP + cs_next_in (ds_strm X); cs_total_in (ds_strm X)]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  replace (zw strm) with (zw (strm + 0)) in Hms by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm X) + len) with (INP + (cs_next_in (ds_strm X) + len)) in Hms by lia.
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm X) + len) (wrap64 (cs_total_in (ds_strm X) + len))) in Hms
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 m X (cset_next_in (ds_strm X) (cs_next_in (ds_strm X) + len))
                0 8%nat (INP + (cs_next_in (ds_strm X) + len)) HDI
                (zsl_upd_next_in s6u_segs m strm zp S (ds_strm X) (cs_next_in (ds_strm X) + len) Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  pose proof (DI_st_strm ROM mem S p zp ds flush ra sp K FR HH m1 _ _ (rb_io (ds_strm X) len)
                16 8%nat (wrap64 (cs_total_in (ds_strm X) + len)) HDI1
                (zsl_upd_total_in s6u_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm X) + len)) Zs1 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  ex1. split; [exact Hms|]. split; [eapply DI_eqst; [exact HDI2 | rewrite ss_ss; reflexivity]|].
  split; [unfold RBREGS; repeat split; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* +0xd0: a0 = len, the saved registers back, sp += 48, ret *)
(* ------------------------------------------------------------------ *)

Lemma rb_e : forall regs (regs0 : bvmap 5 word) m1 m X buf len (r : word),
  DI m1 m X -> RBS m regs0 -> RBREGS regs buf len -> getr regs0 1 = r -> ret_ok r -> 0 <= len < 2 ^ 31 -> 0 <= buf < 2 ^ 63 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0xd0)) : word) m s6u_rom) (mkst R r m s6u_rom)
    /\ getr R 10 = zw len /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 10; 18; 19]%bv = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m1 m X buf len r HDI (C1 & C8 & C9 & C18 & C19) (P8 & P9 & P19 & P2) P1 Hret Hlen Hbuf. open_di HDI.
  rewrite P1 in C1.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  run_gen_open [(8, EVar 34%nat); (9, EVar 35%nat); (19, EVar 41%nat); (2, EAdd (EVar 33%nat) (ELit (-48)))] 20%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40)]
    [(35%nat, 2 ^ 31); (36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 63)]
    [len; bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); buf]. 5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  ex1. split; [exact Hms|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* a callee that only touches a piece of the callee area keeps DI     *)
(* ------------------------------------------------------------------ *)

Local Abbreviation RZ_agree := (DeflKit6u.RZ_agree ROM mem S p zp ds flush ra sp K FR HH).
Local Abbreviation in_GDo := (DeflKit6u.in_GDo S p zp ds sp K FR).
Local Abbreviation in_Fd := (DeflKit6u.in_Fd S p zp ds sp K).

Lemma DI_agree_frame : forall m1 m m' X (a n : Z),
  DI m1 m X -> agree_out [(a, n)] m m' -> sp - K <= a -> a + n <= sp - FR -> 0 <= n ->
  (forall x, m x <> None -> m' x <> None) -> DI m1 m' X.
Proof.
  intros m1 m m' X a n HDI Hag Ha0 Ha1 Hn Hgr.
  pose proof HDI as (HB & HR & HS3).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HB as (_ & _ & _ & _ & Epbl & _).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (wf_lbs _ HWF) as Wlbs.
  unfold mapped in MF.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
  split.
  { unfold BR.
    split; [eapply ds6u_scalars_agree; [exact Hsc | exact Hag | intros x Hx Hin; cbn in Hin; unfold ds6u_SIZE in Hx; lia | lia | unfold ds6u_SIZE; lia]|].
    split; [unfold ds6u_arrays in *; eapply DeflSlow6u_8.arrays_agree_out6u; [exact Har | exact Hag | intros x Hx; cbn in Hx; lia | lia | lia]|].
    split; [exact Hlens|].
    split; [unfold dsl_pendA in Hpend; rewrite Epbl in Hpend; eapply cells_agree_out; [exact Hag | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hpend]|].
    split; [exact Epbl|].
    split; [eapply agree_out_trans; [exact HagF | eapply agree_out_weaken; [exact Hag | intros x Hx; apply in_Fd; cbn in Hx; lia]]|].
    split; [intros x Hx; apply Hgr; apply MS; exact Hx|]. split; [intros x Hx; apply Hgr; apply MP; exact Hx|].
    intros x Hx. apply Hgr. apply HGR0. exact Hx. }
  split; [| exact HS3].
  eapply (RZ_agree m1 m m' _ _ _ _ [(a, n)] HR Hag); try exact Hgr.
  - intros x Hx. apply in_GDo. cbn in Hx. lia.
  - intros x Hx. cbn in Hx. destruct Hx as [Hx|[]]. apply MF. lia.
  - apartF 0%nat 2%nat A02. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 3%nat A03. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 4%nat A04. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 6%nat A06. intros x Hx Hin; cbn in Hin; unfold zsl_SIZE in Hx; lia.
  - apartF 0%nat 8%nat A08. intros x Hx Hin; cbn in Hin; lia.
  - apartF 0%nat 7%nat A07. intros x Hx Hin; cbn in Hin; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* adler32(strm->adler, buf, len) from read_buf (its frame is SP - 176 .. SP - 48) *)
(* ------------------------------------------------------------------ *)

Lemma rb_adl : forall regs m1 m X buf len adler (d : list byte),
  DI m1 m X -> RBREGS regs buf len ->
  rdn s6u_segs m (zw buf) (length d) = Some d -> Z.of_nat (length d) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 176 \/ SP - 48 <= buf) -> adler_canon adler ->
  getr regs 1 = ((waddr! (AddrU.f_read_buf + 0x94)) : word) -> getr regs 10 = zw adler -> getr regs 11 = zw buf ->
  getr regs 12 = zw len ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_adler32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0x94)) : word) m' s6u_rom)
    /\ DI m1 m' X /\ RBREGS R buf len /\ getr R 10 = zw (adler32_upd adler (bZ d))
    /\ agree_out [(SP - 176, 128)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len adler d HDI (P8 & P9 & P19 & P2) Hrd Hld Hlen Hb1 Hb2 Hbap Hcan P1 P10 P11 P12.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & HROMm & _ & MF & _) & _) & _). unfold mapped in MF.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof Hcan as ((Ha0 & Ha1) & _ & _).
  destruct (ADLER m regs adler buf d (SP - 48) ((waddr! (AddrU.f_read_buf + 0x94)) : word) Hrd
              ltac:(lia) Hcan ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; lia) ltac:(lia)
              ltac:(unfold ADLER_FR6U; intros x Hx; apply MF; lia)
              ltac:(unfold ADLER_FR6U; lia)
              HROMm ltac:(apply ret_ok_even; reflexivity)
              P1 P2 P10 P11 ltac:(rewrite Hld; exact P12))
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  unfold ADLER_FR6U in Hag. replace (SP - 48 - 128) with (SP - 176) in Hag by lia.
  exists R, m'. split; [exact Hms|].
  split; [exact (DI_agree_frame m1 m m' X (SP - 176) 128 HDI Hag ltac:(lia) ltac:(lia) ltac:(lia) Hgr)|].
  split.
  { unfold RBREGS. rewrite !Hfr by reflexivity. repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (adler32_upd adler (bZ d))). rewrite A10. unfold adler32_upd.
    rewrite (adler32_z_spec_canon adler buf d Hcan) by lia. reflexivity. }
  split; [exact Hag|]. split; [exact Hgr | exact Hfr].
Qed.

(* E14c: crc32(strm->adler, buf, len) from read_buf (crc32_z's frame is SP - 160 .. SP - 48; the contract from the DKH's
   rom_local6u,          ) *)
Lemma rb_crc : forall regs m1 m X buf len crc (d : list byte),
  DI m1 m X -> RBREGS regs buf len ->
  rdn s6u_segs m (zw buf) (length d) = Some d -> Z.of_nat (length d) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 160 \/ SP - 48 <= buf) -> 0 <= crc < 2 ^ 64 ->
  getr regs 1 = ((waddr! (AddrU.f_read_buf + 0xa8)) : word) -> getr regs 10 = zw crc -> getr regs 11 = zw buf ->
  getr regs 12 = zw len ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_crc32) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_read_buf + 0xa8)) : word) m' s6u_rom)
    /\ DI m1 m' X /\ RBREGS R buf len /\ getr R 10 = zw (crc32_upd crc (bZ d))
    /\ agree_out [(SP - 160, 112)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall r : reg, reg_in r c_clob = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X buf len crc d HDI (P8 & P9 & P19 & P2) Hrd Hld Hlen Hb1 Hb2 Hbap Hc P1 P10 P11 P12.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & HROMm & _ & MF & _) & _) & _). unfold mapped in MF.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  destruct (Crc6u.crc32_run6u_rl ROM (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m regs crc buf d (SP - 48)
              ((waddr! (AddrU.f_read_buf + 0xa8)) : word) Hrd
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia) ltac:(lia)
              ltac:(unfold Crc6u.CRC_FR6U; intros x Hx; apply MF; lia)
              ltac:(unfold Crc6u.CRC_FR6U; lia)
              HROMm ltac:(apply ret_ok_even; reflexivity)
              P1 P2 P10 P11 ltac:(rewrite Hld; exact P12))
    as (R & m' & Hms & A10 & A2 & Hfr & Hag & Hgr).
  symex_pc_lit_in Hms.
  unfold Crc6u.CRC_FR6U in Hag. replace (SP - 48 - 112) with (SP - 160) in Hag by lia.
  exists R, m'. split; [exact Hms|].
  split; [exact (DI_agree_frame m1 m m' X (SP - 160) 112 HDI Hag ltac:(lia) ltac:(lia) ltac:(lia) Hgr)|].
  split.
  { unfold RBREGS. rewrite !Hfr by reflexivity. repeat split; assumption. }
  split.
  { change (reg_get R 10 = zw (crc32_upd crc (bZ d))). rewrite A10. reflexivity. }
  split; [exact Hag|]. split; [exact Hgr | exact Hfr].
Qed.

(* ------------------------------------------------------------------ *)
(* from memcpy's return to read_buf's: the checksum, next_in / total_in, the epilogue *)
(* ------------------------------------------------------------------ *)

Lemma RBS_write_other : forall m regs0 (b : Z) bs,
  RBS m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 40) ->
  40 <= SP <= 2 ^ 63 -> RBS (wbytes m (zw b) bs) regs0.
Proof.
  intros m regs0 b bs (C1 & C8 & C9 & C18 & C19) Hb0 Hb1 Hd Hsp. unfold RBS.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma RBS_agree : forall F m m' regs0,
  RBS m regs0 -> agree_out F m m' -> disj_franges F (SP - 40) 40 -> 40 <= SP <= 2 ^ 63 -> RBS m' regs0.
Proof.
  intros F m m' regs0 (C1 & C8 & C9 & C18 & C19) Hag Hd Hsp. unfold RBS.
  repeat split; (eapply (cell_agree_out s6u_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

Definition RB_CLOB6u : list reg := [1; 2; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 28; 29; 30; 31]%bv.

(* the z_stream after the checksum and the next_in / total_in moves *)
Definition rb_tcs (st : cstrm) (wrap len : Z) (bs : list byte) : cstrm :=
  rb_io (if wrap =? 1 then cset_adler st (adler32_upd (cs_adler st) (bZ bs))
         else if wrap =? 2 then cset_adler st (crc32_upd (cs_adler st) (bZ bs)) else st) len.

Lemma rb_tail : forall regs (regs0 : bvmap 5 word) m0 m X buf len (bs : list byte) (r : word),
  DI m0 m X -> RBS m regs0 -> RBREGS regs buf len -> getr regs 18 = zw len -> getr regs0 1 = r -> ret_ok r ->
  rdn s6u_segs m (zw buf) (length bs) = Some bs -> cells s6u_segs m buf 1 1 len (fun i => bnth bs (Z.to_nat i)) ->
  Z.of_nat (length bs) = len -> 0 < len < 2 ^ 31 ->
  1 <= buf -> buf + len <= 2 ^ 63 -> (buf + len <= SP - 176 \/ SP <= buf) -> (buf + len <= strm \/ strm + 112 <= buf) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + len <= arr_len (cs_input (ds_strm X)) ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_read_buf + 0x60)) : word) m s6u_rom) (mkst R r M s6u_rom)
    /\ DI m0 M (set_strm X (rb_tcs (ds_strm X) (ds_wrap X) len bs))
    /\ getr R 10 = zw len /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ cells s6u_segs M buf 1 1 len (fun i => bnth bs (Z.to_nat i))
    /\ (forall x, m x <> None -> M x <> None)
    /\ (forall r' : reg, reg_in r' RB_CLOB6u = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m0 m X buf len bs r HDI HRS HRG P18 P1 Hret Hrd Hcl Hlb Hlen Hb1 Hb2 Hbf Hbs Hw Hcan Had Hni Hnl Hti.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & _ & Hstrm & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apartF 0%nat 6%nat A06.
  assert (Hbuf : 0 <= buf < 2 ^ 63) by lia.
  destruct (rb_b regs m0 m X buf len HDI HRG P18 Hw Hbuf Hlen Had) as (R1 & Hms1 & HR1 & R118 & Hadl & Hcrc & Hfr1).
  unfold rbb_pc in Hms1. unfold rb_tcs.
  destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1]; [|destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]].
  - destruct (Hadl W1) as (A10 & A11 & A12 & A1).
    destruct (rb_adl R1 m0 m X buf len (cs_adler (ds_strm X)) bs HDI HR1 Hrd Hlb Hlen Hb1 Hb2 ltac:(lia) (Hcan W1)
                A1 A10 A11 A12)
      as (R2 & m2 & Hms2 & HDI2 & HR2 & B10 & Hag2 & Hgr2 & Hfr2).
    assert (B10' : 0 <= adler32_upd (cs_adler (ds_strm X)) (bZ bs) < 2 ^ 64).
    { pose proof (adler32_model_canon (cs_adler (ds_strm X)) (bZ bs)) as ((Hn0 & Hn1) & _ & _). unfold adler32_upd. lia. }
    destruct (rb_c R2 m0 m2 X buf len _ HDI2 HR2 B10 B10') as (R3 & Hms3 & HDI3 & HR3 & Hfr3).
    destruct (rb_d R3 m0 _ _ buf len HDI3 HR3
                ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), R118; reflexivity) Hlen Hbuf
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia))
      as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            eapply RBS_agree; [exact HRS | exact Hag2 | intros x Hx Hin; cbn in Hin; lia | lia]);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            eapply cells_agree_out; [exact Hag2 | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hcl])
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply DI_eqst; [exact HDI4 | rewrite ss_ss; reflexivity]|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; apply Hgr2; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr3 r') by reflexivity.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - (* E14c: wrap 2, crc32 *)
    destruct (Hcrc W2) as (A10 & A11 & A12 & A1).
    destruct (rb_crc R1 m0 m X buf len (cs_adler (ds_strm X)) bs HDI HR1 Hrd Hlb Hlen Hb1 Hb2 ltac:(lia) Had
                A1 A10 A11 A12)
      as (R2 & m2 & Hms2 & HDI2 & HR2 & B10 & Hag2 & Hgr2 & Hfr2).
    assert (B10' : 0 <= crc32_upd (cs_adler (ds_strm X)) (bZ bs) < 2 ^ 64).
    { assert (Hb : forall b, In b (bZ bs) -> 0 <= b < 256).
      { intros b Hb. try unfold bZ in Hb. apply in_map_iff in Hb as (x & <- & _).
        pose proof (bv_unsigned_in_range _ x) as Rx. unfold bv_modulus in Rx. cbn in Rx. lia. }
      pose proof (crc32_upd_range (cs_adler (ds_strm X)) (bZ bs) Hb). lia. }
    destruct (rb_c2 R2 m0 m2 X buf len _ HDI2 HR2 B10 B10') as (R3 & Hms3 & HDI3 & HR3 & Hfr3).
    destruct (rb_d R3 m0 _ _ buf len HDI3 HR3
                ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl), R118; reflexivity) Hlen Hbuf
                ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia))
      as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            eapply RBS_agree; [exact HRS | exact Hag2 | intros x Hx Hin; cbn in Hin; lia | lia]);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 3 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            eapply cells_agree_out; [exact Hag2 | intros x Hx Hin; cbn in Hin; lia | cbn; lia | lia | lia | exact Hcl])
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2|]; eapply msteps_trans; [exact Hms3|];
                           eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply DI_eqst; [exact HDI4 | rewrite ss_ss; reflexivity]|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; apply Hgr2; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr3 r') by reflexivity.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - destruct (rb_d R1 m0 m X buf len HDI HR1 R118 Hlen Hbuf Hni Hnl Hti) as (R4 & Hms4 & HDI4 & HR4 & Hfr4).
    lazymatch type of Hms4 with msteps _ _ (mkst _ _ ?M4 _) =>
      assert (HRS4 : RBS M4 regs0)
        by (repeat (apply RBS_write_other; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia | lia ]);
            exact HRS);
      assert (Hcl4 : cells s6u_segs M4 buf 1 1 len (fun i => bnth bs (Z.to_nat i)))
        by (do 2 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]);
            exact Hcl)
    end.
    destruct (rb_e R4 regs0 m0 _ _ buf len r HDI4 HRS4 HR4 P1 Hret ltac:(lia) Hbuf) as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    eexists R5, _. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HDI4|].
    repeat (split; [assumption|]).
    split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
    intros r' Hr'.
    rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    rewrite (Hfr4 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf(strm, strm->next_out, size): the whole call                *)
(* ------------------------------------------------------------------ *)

(* the z_stream read_buf leaves behind, without the bytes it copied (read_buf's caller emits them and moves
   next_out / avail_out / total_out) *)
Definition rbx_cs (st : cstrm) (wrap n : Z) : cstrm :=
  let bytes := arr_slice (cs_input st) (cs_next_in st) n in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  rb_io (if wrap =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
         else if wrap =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) n.

Lemma call_rbo : forall regs m1 m X size (ra' : word),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw strm ->
  getr regs 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) -> getr regs 12 = zw size ->
  0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> rb_n X size <= cs_avail_out (ds_strm X) -> 0 < cs_avail_out (ds_strm X) ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let n := rb_n X size in
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ getr R 10 = zw n /\ getr R 2 = zw SP /\ getr R 1 = ra'
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18 /\ getr R 19 = getr regs 19
    /\ (forall r : reg, reg_in r RB_CLOB6u = false -> getr R r = getr regs r)
    /\ (n = 0 -> DI m1 M X)
    /\ (n <> 0 -> exists M0,
          DI M0 M (set_strm X (rbx_cs (ds_strm X) (ds_wrap X) n))
          /\ agree_out (DeflKit6u.GDo S p zp ds sp K FR (cs_emit (ds_strm X) bytes)) m1 M0
          /\ cells s6u_segs M (OUTB + olen) 1 1 n
               (fun i => bnth (fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) (Z.to_nat i))).
Proof.
  intros regs m1 m X size ra' HDI Hret P1 P2 P10 P11 P12 Hsize Hai Hnao Hao1 Hni Hnl Hw Hcan Had Hti Hib n olen bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  apartF 0%nat 7%nat A07. apartF 6%nat 7%nat A67. apartF 7%nat 8%nat A78. pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO.
  assert (Hbuf : 0 <= OUTB + olen < 2 ^ 63) by (subst olen; lia).
  assert (Hn : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold rb_n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
  destruct (rb_a regs m1 m X (OUTB + olen) size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRSa & HRGa & Hregs & Hfr1).
  fold n in Hms1, HDIa, HRGa, Hregs.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - (* nothing to read: straight to the epilogue *)
    rewrite N0 in HRGa.
    destruct (rb_e R1 regs m1 MA X (OUTB + olen) 0 ra' HDIa HRSa HRGa P1 Hret ltac:(lia) Hbuf)
      as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    exists R5, MA. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|].
    split; [rewrite N0; exact E10|]. repeat (split; [assumption|]).
    split.
    { intros r' Hr'. rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity. }
    split; [intros _; exact HDIa | intros Hc; exfalso; exact (Hc N0)].
  - destruct (Hregs N0) as (A18 & A10 & A11 & A12 & A1).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
    pose proof HDIa as (_ & (_ & _ & _ & _ & ZiA & _ & (_ & _ & HAGa & _ & HGRa) & _) & _).
    unfold zsl_input in ZiA. cbn [ds_strm set_strm cs_input cset_avail_in] in ZiA.
    assert (Hrd : rdn s6u_segs MA (zw (INP + cs_next_in (ds_strm X))) (Z.to_nat n) = Some bs).
    { subst bs. apply (cells_rdn s6u_segs MA INP (arr_len (cs_input (ds_strm X)))); try lia.
      - rewrite Ein in ZiA |- *. exact ZiA.
      - rewrite Ein in *. lia. }
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
    destruct (MEMCPY MA R1 (OUTB + olen) (INP + cs_next_in (ds_strm X)) (Z.to_nat n) bs
                ((waddr! (AddrU.f_read_buf + 0x60)) : word) Hrd
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Ein in *; lia) ltac:(rewrite Ein in *; lia)
                ltac:(intros x Hx; apply HGRa; apply M7; subst olen; lia)
                ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
      as (R2 & Hms2 & B10 & Hfr2).
    symex_pc_lit_in Hms2.
    set (M0 := wbytes MA (zw (OUTB + olen)) bs) in *.
    pose proof (DeflKit6u.DI_out_self ROM mem S p zp ds flush ra sp K FR HH m1 MA _ bs HDIa
                  ltac:(rewrite Hlb; cbn; lia)) as HDI0.
    fold M0 in HDI0.
    assert (HRS0 : RBS M0 regs) by (apply RBS_write_other; [exact HRSa | lia | rewrite Hlb; lia | rewrite Hlb; lia | lia]).
    assert (HRG2 : RBREGS R2 (OUTB + olen) n).
    { destruct HRGa as (Q8 & Q9 & Q19 & Q2). unfold RBREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    assert (Hrd0 : rdn s6u_segs M0 (zw (OUTB + olen)) (length bs) = Some bs).
    { subst M0. pose proof (rdn_wbytes_hit s6u_segs bs MA (zw (OUTB + olen))) as H.
      rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
    pose proof (memcpy_dst_cells6u MA (OUTB + olen) bs ltac:(lia) ltac:(rewrite Hlb; lia)) as Hcl0. fold M0 in Hcl0.
    rewrite Hlb, Z2Nat.id in Hcl0 by lia.
    destruct (rb_tail R2 regs M0 M0 _ (OUTB + olen) n bs ra' HDI0 HRS0 HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) P1 Hret Hrd0 Hcl0
                ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia) ltac:(subst olen; lia) ltac:(subst olen; lia) ltac:(subst olen; lia)
                ltac:(cbn; exact Hw) ltac:(cbn; exact Hcan) ltac:(cbn; exact Had)
                ltac:(cbn; exact Hni) ltac:(cbn; exact Hnl) ltac:(cbn; exact Hti))
      as (R5 & M5 & Hms5 & HDI5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hcl5 & Hgr5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
    repeat (split; [assumption|]).
    split.
    { intros r' Hr'. rewrite (Hfr5 r') by exact Hr'.
      rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
      apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity. }
    split; [intros Hc; exfalso; exact (N0 Hc)|].
    intros _. exists M0.
    assert (EbZ : bZ bs = bytes).
    { subst bs bytes. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    split.
    { eapply DI_eqst; [exact HDI5|]. rewrite ss_ss. unfold rb_tcs, rbx_cs. rewrite EbZ. reflexivity. }
    split.
    { assert (El : Z.of_nat (length (cs_out_rev (cs_emit (ds_strm X) bytes))) = olen + n).
      { subst olen bytes. unfold cs_emit. dsred. rewrite List.rev_append_rev, length_app, length_rev.
        unfold arr_slice. rewrite arr_slice_nat_length. lia. }
      subst M0. apply agree_out_wbytes; [| lia | rewrite Hlb; lia |].
      - eapply agree_out_weaken; [exact HAGa|]. unfold DeflKit6u.GDo. cbn [in_franges ds_strm set_strm cs_out_rev cset_avail_in].
        rewrite El. fold olen. intros x Hx. clear - Hx Hn; lia.
      - unfold DeflKit6u.GDo. rewrite El. do 7 apply sub_franges_later. apply sub_franges_here; rewrite ?Hlb; lia. }
    exact Hcl5.
Qed.

(* ------------------------------------------------------------------ *)
(* read_buf(strm, window + off, size): the copy into the window keeps DI *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_window : forall m1 m X off n,
  DI m1 m X -> 0 <= off -> 0 <= n -> off + n <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X)) ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  let bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n) in
  let bytes := arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n in
  DI m1 (wbytes m (zw (W + off)) bs) (set_window X (arr_upd (ds_window X) off bytes)).
Proof.
  intros m1 m X off n HDI Hoff Hn Hon Hni Hnl Hib bs bytes.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
  apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 3%nat A23. apartF 2%nat 4%nat A24.
  apartF 2%nat 6%nat A26. apartF 2%nat 7%nat A27. apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as M2. unfold ZRF in M2. cbn [nth fst snd] in M2.
  split.
  { apply (DeflKit6u.BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HB | lia | lia | lia | lia |].
    intros x Hx. apply in_Fd. lia. }
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6u.RZ.
  pose proof Hnl as Hnl0. rewrite Ein in Hnl0.
  split.
  { rewrite arr_len_upd, Lw.
    pose proof (cells_wbytes_bytes s6u_segs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. subst bytes.
    rewrite (arr_get_upd _ _ _ _ 0). unfold arr_inb. rewrite Lw, Hlb, arr_slice_length.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat (Z.to_nat n))), (Z.ltb_spec i (off + Z.max 0 n)),
      (Z.leb_spec 0 i), (Z.ltb_spec i (2 * ws)); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hib; lia).
    unfold arr_slice. rewrite arr_slice_nat_nth by lia. f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?Hlb; [exact Zi | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [unfold zsl_outA6u in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6u.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold DeflKit6u.GDo. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6u.CST in *. rewrite arr_len_upd. exact HC.
Qed.

(* the model's read_buf into the window, for wrap 0 / 1 / 2 *)
Lemma read_buf_win_eq : forall X off size,
  0 <= ds_wrap X <= 2 ->
  read_buf X (RB_window off) size =
  (if rb_n X size =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (rb_n X size))))
          (rbx_cs (ds_strm X) (ds_wrap X) (rb_n X size)),
   rb_n X size).
Proof.
  intros X off size Hw. unfold read_buf, rb_n, rbx_cs, rb_io. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); destruct (_ =? 0) eqn:E; [rewrite Z.eqb_eq in E; rewrite E; reflexivity | |
    rewrite Z.eqb_eq in E; rewrite E; reflexivity |];
    (destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1];
     [ dsred; rewrite W1; reflexivity
     | dsred; destruct (Z.eqb_spec (ds_wrap X) 1); [lia|]; destruct (Z.eqb_spec (ds_wrap X) 2); reflexivity ]).
Qed.

Lemma sws_sw : forall X a w b, set_strm (set_window (set_strm X a) w) b = set_strm (set_window X w) b.
Proof. intros [] a w b. reflexivity. Qed.

Lemma call_rbw : forall regs m1 m X off size (ra' : word),
  DI m1 m X -> ret_ok ra' -> getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw strm ->
  getr regs 11 = zw (W + off) -> getr regs 12 = zw size ->
  0 <= size < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= off < 2 * ws -> off + rb_n X size <= 2 * ws ->
  0 <= cs_next_in (ds_strm X) -> cs_next_in (ds_strm X) + rb_n X size <= arr_len (cs_input (ds_strm X)) ->
  0 <= ds_wrap X <= 2 -> (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm X) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  exists R M,
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_read_buf) : word) m s6u_rom) (mkst R ra' M s6u_rom)
    /\ DI m1 M (fst (read_buf X (RB_window off) size)) /\ getr R 10 = zw (snd (read_buf X (RB_window off) size))
    /\ getr R 2 = zw SP /\ getr R 1 = ra'
    /\ getr R 8 = getr regs 8 /\ getr R 9 = getr regs 9 /\ getr R 18 = getr regs 18 /\ getr R 19 = getr regs 19
    /\ (forall r : reg, reg_in r RB_CLOB6u = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X off size ra' HDI Hret P1 P2 P10 P11 P12 Hsize Hai Hoff Hon Hni Hnl Hw Hcan Had Hti Hib.
  rewrite (read_buf_win_eq X off size Hw). cbn [fst snd].
  set (n := rb_n X size) in *.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartF 0%nat 2%nat A02. apartF 2%nat 6%nat A26. apartF 2%nat 8%nat A28.
  assert (Hbuf : 0 <= W + off < 2 ^ 63) by lia.
  assert (Hn : 0 <= n <= size /\ n <= cs_avail_in (ds_strm X)) by (subst n; unfold rb_n; destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); lia).
  destruct (rb_a regs m1 m X (W + off) size HDI P10 P11 P12 P2 Hbuf Hsize Hai Hni Hnl)
    as (R1 & MA & Hms1 & HDIa & HRSa & HRGa & Hregs & Hfr1).
  fold n in Hms1, HDIa, HRGa, Hregs.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  - rewrite N0 in HRGa.
    destruct (rb_e R1 regs m1 MA X (W + off) 0 ra' HDIa HRSa HRGa P1 Hret ltac:(lia) Hbuf)
      as (R5 & Hms5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hfr5).
    exists R5, MA. split; [eapply msteps_trans; [exact Hms1 | exact Hms5]|].
    split; [exact HDIa|]. split; [rewrite N0; exact E10|]. repeat (split; [assumption|]).
    intros r' Hr'. rewrite (Hfr5 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
  - destruct (Hregs N0) as (A18 & A10 & A11 & A12 & A1).
    set (bs := fbytes (arr_get (cs_input (ds_strm X))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    assert (Hlb : length bs = Z.to_nat n) by (subst bs; apply fbytes_length).
    pose proof HDIa as (_ & (_ & _ & _ & _ & ZiA & _ & (_ & _ & _ & _ & HGRa) & _) & _).
    unfold zsl_input in ZiA. cbn [ds_strm set_strm cs_input cset_avail_in] in ZiA.
    assert (Hrd : rdn s6u_segs MA (zw (INP + cs_next_in (ds_strm X))) (Z.to_nat n) = Some bs).
    { subst bs. apply (cells_rdn s6u_segs MA INP (arr_len (cs_input (ds_strm X)))); try lia.
      - rewrite Ein in ZiA |- *. exact ZiA.
      - rewrite Ein in *. lia. }
    pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as M2. unfold ZRF in M2. cbn [nth fst snd] in M2.
    destruct (MEMCPY MA R1 (W + off) (INP + cs_next_in (ds_strm X)) (Z.to_nat n) bs
                ((waddr! (AddrU.f_read_buf + 0x60)) : word) Hrd
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Ein in *; lia) ltac:(rewrite Ein in *; lia)
                ltac:(intros x Hx; apply HGRa; apply M2; lia)
                ltac:(apply ret_ok_even; reflexivity) A1 A10 A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
      as (R2 & Hms2 & B10 & Hfr2).
    symex_pc_lit_in Hms2.
    pose proof (DI_st_window m1 MA (set_strm X (cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n))) off n HDIa
                  ltac:(lia) ltac:(lia) ltac:(lia) Hni Hnl Hib) as HDI0.
    cbv zeta in HDI0. fold bs in HDI0.
    set (M0 := wbytes MA (zw (W + off)) bs) in *.
    assert (HRS0 : RBS M0 regs) by (apply RBS_write_other; [exact HRSa | lia | rewrite Hlb; lia | rewrite Hlb; lia | lia]).
    assert (HRG2 : RBREGS R2 (W + off) n).
    { destruct HRGa as (Q8 & Q9 & Q19 & Q2). unfold RBREGS. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
    assert (Hrd0 : rdn s6u_segs M0 (zw (W + off)) (length bs) = Some bs).
    { subst M0. pose proof (rdn_wbytes_hit s6u_segs bs MA (zw (W + off))) as H.
      rewrite u_zw_small in H by lia. apply H. rewrite Hlb. lia. }
    pose proof (memcpy_dst_cells6u MA (W + off) bs ltac:(lia) ltac:(rewrite Hlb; lia)) as Hcl0. fold M0 in Hcl0.
    rewrite Hlb, Z2Nat.id in Hcl0 by lia.
    destruct (rb_tail R2 regs m1 M0 _ (W + off) n bs ra' HDI0 HRS0 HRG2
                ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) P1 Hret Hrd0 Hcl0
                ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(cbn; exact Hw) ltac:(cbn; exact Hcan) ltac:(cbn; exact Had)
                ltac:(cbn; exact Hni) ltac:(cbn; exact Hnl) ltac:(cbn; exact Hti))
      as (R5 & M5 & Hms5 & HDI5 & E10 & E2 & E1 & E8 & E9 & E18 & E19 & Hcl5 & Hgr5 & Hfr5).
    exists R5, M5.
    split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms5]|].
    assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n).
    { subst bs. unfold arr_slice. apply bZ_fbytes_slice. intros i Hi. apply Hib. rewrite Z2Nat.id in Hi by lia. lia. }
    split.
    { eapply DI_eqst; [exact HDI5|]. rewrite sws_sw. unfold rb_tcs, rbx_cs. rewrite EbZ. reflexivity. }
    repeat (split; [assumption|]).
    intros r' Hr'. rewrite (Hfr5 r') by exact Hr'.
    rewrite (Hfr2 r') by (eapply reg_in_sub; [|exact Hr']; reflexivity).
    apply Hfr1. eapply reg_in_sub; [|exact Hr']; reflexivity.
Qed.

End Walk.
End FXG.
