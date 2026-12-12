(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/E1/SymEx2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import
  PropExec CatExec CatSim SeqExec StoreOk SymExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SymEx2 () := KReplay.lz_vm "#$+_I47Corelib4Init9Datatypes3nat00!sE,7Numbers7BinNums1Z!sD/!sc$5Logic2eq!s@4!s},6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2E1:SymEx2Expr7blookupC:!t'k6!t'%3FXG5vb_idK!uPC1!v483and00C56Stdlib6ZArith6BinInt1Z3powK!w2?2!sD=8positive!sKI3C!tn2Peano2ltK!xy@2!sEA1K!ul<1C!sA77f_equalC5!u%+!ty&6IntDef!v3%!sb86eq_symC4!vl&9micromega;ZifyClasses;rew_iff_rev!w?<!un0!w>61!t3B5mkrel!t,<6of_nat!sF34Znat5Nat2Z6inj_!wC4!|Y,1!w><4list01I!to5:ZM!tz,!t?$!{j$!}M>!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!#4LF1!~O<!sg0!#6z92!#6z75False!#:M94True!u}4!sB/!ta99!s{$_!zI$5stdpp9bitvector;definitions2bv!t+/!#3i3N02I!#;Qv4venv!~P?prod00!tJyexpr00I!#<tv6region!t+{sentry00C!vV;8list!xe$!tNw8sidecond!uV{lk_res00!#AXw6!#B\$K!z2A1!tJx9scs_denot!{Y,5Lists7ListDef6Forall!urz5dj_ok!t%x7flat!t'{:log_hulled!t-y!|_$_flat!t-x3r_s!#Cd=e!tCx4r_lo!#IC<add!tE{hiC8!t$h8PropExec3rdn!}Hymem!}H%!#ORw2zw!s~yedC!#3H:firstn!sE;5skipn!#J&<to_natC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytesK!#8c~3!#K1A2K!#<a~!#E@+!vt%4List:!#7Z$_inv!sE7?!sE,_tail!{-x;hull_covers!#4qxe_!t#|k!t#{w!#R2=9is_nonneg!{s<>pow_po!sND:pow!sJ&K!#RGL2!#NOC5Psatz06!sOK2!tLN1!#SM?3!sD@2!#SME8!sJF5!#QIH3!#R;D!sIF2!sIE7!#7Rw8expr_eqb!#H};4andb!#=@<leb!#6Q~02!tI=su!u+=3or!tf~es!#HRzmay_alia!#4}x9find_hul!#86x8dj_known!w@x!#O@+3!#CHi7CatExec6wbytes!|ox6ed!|m@9andb_prop!#A,<leb_le!#3%D4!#Y^78!#[A$_r!|X=max!sa9!#f{$fl!#fBA6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#gWDapp!so?@!#gZ$_!#D]$_eq!up<8max_spec!#q?8or!#d67!#:~74!wf>3Pol!#hV-!#jE53!#:1E6!sJF3!#:UH1C;!}Yv5Sound>rdn_!|a%_sub!vy3!#p<%e!#[i33Nat3add!#lZCe!sH+5!sG$8!sy$Na!shG7inj_add!#f4A!{2,4Bool!s'$8or!}`&!vZ}?!vZ/kip!#3>;6length!tY~E!t0%_!#MU/'!#zP9x00!tY~;!#:V'_s!t5~<!t5,In!#MD62In!#5~73iff!s?,7!#4W%9MorphismsDiff_impl_subrelatio!t/8=!#NM%f!s,$!}Z~>!#=A&!#oJ$!t8~:!#cY$_acc!#C4<ap!|c~d=!#c`'_ap!$$ix8sc!t0%!#3^+!#dj82".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PropExec.FPState}.


Record region : Type := RG { r_s : expr; r_lo : Z; r_hi : Z }.

Record sentry : Type := SE { e_s : expr; e_k : Z; e_w : nat; e_v : expr }.

Record sym_state : Type := SS {
  s_pc   : expr;
  s_regs : list expr;
  s_log  : list sentry;
  s_next : nat;
  s_vb   : bounds;
  s_flat : list region;
  s_dj   : list (region * region);
  s_sok  : list region;
  s_rd   : list (expr * Z * nat * expr)
}.

Definition ridx (r : reg) : nat := Z.to_nat (bv_unsigned r).

Definition sr_get (sr : list expr) (r : reg) : expr :=
  if bv_eqb r 0 then ELit 0 else nth (ridx r) sr (ELit 0).

Fixpoint sr_upd (sr : list expr) (n : nat) (e : expr) : list expr :=
  match n with
  | O => match sr with [] => [e] | _ :: t => e :: t end
  | S n' => match sr with
            | [] => ELit 0 :: sr_upd [] n' e
            | h :: t => h :: sr_upd t n' e
            end
  end.

Definition sset (ss : sym_state) (rd : reg) (e : expr) (npc : expr) : sym_state :=
  SS npc (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) e)
     (s_log ss) (s_next ss) (s_vb ss) (s_flat ss) (s_dj ss) (s_sok ss) (s_rd ss).


Inductive sidecond : Type :=
| SCBr      (taken : bool) (c : branch_cond) (a b : expr)
| SCFlat    (r : region)
| SCDisj    (r1 r2 : region)
| SCStoreOk (r : region)
| SCRead    (s : expr) (k : Z) (n : nat) (v : expr)
| SCJump    (e : expr).

Definition flat_ok (E : venv) (r : region) : Prop :=
  0 <= ed E (r_s r) + r_lo r /\ ed E (r_s r) + r_hi r <= 2 ^ 64.

Definition dj_ok (E : venv) (p : region * region) : Prop :=
  let (r1, r2) := p in
  ed E (r_s r1) + r_hi r1 <= ed E (r_s r2) + r_lo r2
  \/ ed E (r_s r2) + r_hi r2 <= ed E (r_s r1) + r_lo r1.

Definition br_ok (E : venv) (t : bool) (c : branch_cond) (a b : expr) : Prop :=
  match c, t with
  | BC_EQ, true | BC_NE, false => ed E a = ed E b
  | BC_EQ, false | BC_NE, true => ed E a <> ed E b
  | BC_LT, true | BC_LTU, true | BC_GE, false | BC_GEU, false => ed E a < ed E b
  | BC_LT, false | BC_LTU, false | BC_GE, true | BC_GEU, true => ed E b <= ed E a
  end.

Section WithSegs.
Variable segs : list Segment.

Definition sok_ok (base : word -> option byte) (E : venv) (r : region) : Prop :=
  flat_ok E r /\ r_lo r <= r_hi r /\
  RiscvSemantics.store_ok segs base (zw (ed E (r_s r) + r_lo r)) (Z.to_nat (r_hi r - r_lo r)) = true.

Definition sc_denot (base : word -> option byte) (E : venv) (sc : sidecond) : Prop :=
  match sc with
  | SCBr t c a b => br_ok E t c a b
  | SCFlat r => flat_ok E r
  | SCDisj r1 r2 => dj_ok E (r1, r2)
  | SCStoreOk r => sok_ok base E r
  | SCRead s k n v =>
      exists bs, rdn segs base (zw (ed E s + k)) n = Some bs /\ bytes_le_to_Z bs = ed E v
  | SCJump e => zw (Z.land (ed E e) (-2)) = zw (ed E e)
  end.

Definition scs_denot base E (l : list sidecond) : Prop := Forall (sc_denot base E) l.

Fixpoint find_hull (l : list region) (s : expr) : option region :=
  match l with
  | [] => None
  | r :: rest => if expr_eqb (r_s r) s then Some r else find_hull rest s
  end.

Fixpoint replace_hull (l : list region) (r : region) : list region :=
  match l with
  | [] => [r]
  | r' :: rest => if expr_eqb (r_s r') (r_s r) then r :: rest else r' :: replace_hull rest r
  end.

Definition in_region (r : region) (s : expr) (k : Z) (n : Z) : bool :=
  expr_eqb (r_s r) s && (r_lo r <=? k) && (k + n <=? r_hi r).



Definition regs_ok (E : venv) (sr : list expr) (regs : bvmap 5 word) : Prop :=
  forall r : reg, getr regs r = zw (ed E (sr_get sr r)).

Fixpoint mem_denot (E : venv) (base : word -> option byte) (log : list sentry)
  : word -> option byte :=
  match log with
  | [] => base
  | SE s k w v :: rest =>
      wbytes (mem_denot E base rest) (zw (ed E s + k)) (Z_to_le_bytes w (ed E v))
  end.

Definition entry_flat (E : venv) (e : sentry) : Prop :=
  0 <= ed E (e_s e) + e_k e /\ ed E (e_s e) + e_k e + Z.of_nat (e_w e) <= 2 ^ 64.

Definition hull_covers (fl : list region) (s : expr) (k n : Z) : Prop :=
  exists r, find_hull fl s = Some r /\ r_lo r <= k /\ k + n <= r_hi r.

Definition log_hulled (fl : list region) (log : list sentry) : Prop :=
  Forall (fun e => hull_covers fl (e_s e) (e_k e) (Z.of_nat (e_w e))) log.

Definition rd_ok (base : word -> option byte) (E : venv) (c : expr * Z * nat * expr) : Prop :=
  let '(s, k, n, v) := c in
  exists bs, rdn segs base (zw (ed E s + k)) n = Some bs /\ bytes_le_to_Z bs = ed E v.

Definition inv_ok (base : word -> option byte) (E : venv) (ss : sym_state) : Prop :=
  vars_ok E (s_vb ss)
  /\ Forall (flat_ok E) (s_flat ss)
  /\ Forall (dj_ok E) (s_dj ss)
  /\ Forall (sok_ok base E) (s_sok ss)
  /\ Forall (entry_flat E) (s_log ss)
  /\ log_hulled (s_flat ss) (s_log ss)
  /\ Forall (rd_ok base E) (s_rd ss).

Definition st_ok (E : venv) (base rom : word -> option byte)
                 (ss : sym_state) (ms : machine_state) : Prop :=
  exists regs, ms = mkst regs (zw (ed E (s_pc ss))) (mem_denot E base (s_log ss)) rom
          /\ regs_ok E (s_regs ss) regs
          /\ inv_ok base E ss.


Definition note_flat (fl : list region) (s : expr) (k n : Z)
  : list region * region * list sidecond :=
  match find_hull fl s with
  | Some r =>
      if (r_lo r <=? k) && (k + n <=? r_hi r) then (fl, r, [])
      else let r' := RG s (Z.min (r_lo r) k) (Z.max (r_hi r) (k + n)) in
           (replace_hull fl r', r', [SCFlat (RG s k (k + n))])
  | None => let r' := RG s k (k + n) in (r' :: fl, r', [SCFlat r'])
  end.

Fixpoint dj_known (l : list (region * region)) (a b : region) : bool :=
  match l with
  | [] => false
  | (x, y) :: rest =>
      (in_region x (r_s a) (r_lo a) (r_hi a - r_lo a) && in_region y (r_s b) (r_lo b) (r_hi b - r_lo b))
      || (in_region y (r_s a) (r_lo a) (r_hi a - r_lo a) && in_region x (r_s b) (r_lo b) (r_hi b - r_lo b))
      || dj_known rest a b
  end.

Fixpoint may_alias (ma : list (expr * expr)) (s s' : expr) : bool :=
  match ma with
  | [] => false
  | (x, y) :: rest => (expr_eqb x s && expr_eqb y s') || (expr_eqb x s' && expr_eqb y s)
                      || may_alias rest s s'
  end.

Inductive lk_res : Type :=
| LKStuck
| LKHit (delta : Z) (w : nat) (v : expr)
| LKBase.

Fixpoint lookup (ma : list (expr * expr)) (fl : list region)
                (log : list sentry) (s : expr) (k : Z) (n : Z) (ra : region)
                (dj : list (region * region)) (acc : list sidecond)
  : lk_res * list (region * region) * list sidecond :=
  match log with
  | [] => (LKBase, dj, acc)
  | SE s' k' w v :: rest =>
      if expr_eqb s s' then
        if (k' <=? k) && (k + n <=? k' + Z.of_nat w) then (LKHit (k - k') w v, dj, acc)
        else if (k + n <=? k') || (k' + Z.of_nat w <=? k) then lookup ma fl rest s k n ra dj acc
        else (LKStuck, dj, acc)
      else if may_alias ma s s' then (LKStuck, dj, acc)
      else
        match find_hull fl s' with
        | None => (LKStuck, dj, acc)
        | Some rb =>
            if dj_known dj ra rb then lookup ma fl rest s k n ra dj acc
            else lookup ma fl rest s k n ra ((ra, rb) :: dj) (SCDisj ra rb :: acc)
        end
  end.

Fixpoint sok_known (l : list region) (s : expr) (k n : Z) : bool :=
  match l with
  | [] => false
  | r :: rest => in_region r s k n || sok_known rest s k n
  end.

Fixpoint rd_known (l : list (expr * Z * nat * expr)) (s : expr) (k : Z) (n : nat) : option expr :=
  match l with
  | [] => None
  | (s', k', n', v) :: rest =>
      if expr_eqb s s' && Z.eqb k k' && Nat.eqb n n' then Some v else rd_known rest s k n
  end.


Definition msize_bytes (sz : msize) : nat :=
  match sz with SZ1 => 1 | SZ2 => 2 | SZ4 => 4 | SZ8 => 8 end%nat.

Record aview : Type := AV { av_part : expr; av_k0 : Z; av_w : nat; av_f : nat; av_idx : expr }.

Record cfg : Type := CFG {
  c_fb    : bounds;
  c_ma    : list (expr * expr);
  c_rets  : list expr;
  c_stops : list Z;
  c_av    : list aview
}.

Fixpoint av_lookup (l : list aview) (s : expr) (k : Z) (n : nat) : option expr :=
  match l with
  | [] => None
  | AV s' k0 w f idx :: rest =>
      if expr_eqb s s' && Nat.eqb n w && Z.eqb ((k - k0) mod Z.of_nat w) 0
      then Some (EApp1 f (mkAdd idx (ELit ((k - k0) / Z.of_nat w))))
      else av_lookup rest s k n
  end.

Definition pick_read (av : list aview) (s : expr) (k : Z) (n : nat) (next : nat)
           (rds : list (option expr)) : expr * bool * list (option expr) :=
  match av_lookup av s k n with
  | Some e => (e, false, rds)
  | None =>
      match rds with
      | Some e :: t => (e, false, t)
      | None :: t => (EVar next, true, t)
      | [] => (EVar next, true, [])
      end
  end.

Lemma pick_read_fresh : forall av s k n next rds rv rds',
  pick_read av s k n next rds = (rv, true, rds') -> rv = EVar next.
Proof.
  intros av s k n next rds rv rds' H. unfold pick_read in H.
  destruct (av_lookup av s k n); [congruence|].
  destruct rds as [|[e|] t]; congruence.
Qed.

Definition lit4 (p : expr) : expr := mkAdd p (ELit 4).

Section Step.
Variable C : cfg.

Definition zbits (sz : msize) : Z :=
  match sz with SZ1 => 8 | SZ2 => 16 | SZ4 => 32 | SZ8 => 64 end.

Definition load_result (vb : bounds) (sz : msize) (sgn : bool) (raw : expr) : expr :=
  match sz, sgn with
  | SZ1, true => mkSx vb (c_fb C) 8 raw
  | SZ2, true => mkSx vb (c_fb C) 16 raw
  | SZ4, true => mkSx vb (c_fb C) 32 raw
  | _, _ => raw
  end.

Definition step (i : instr) (ss : sym_state) (rds : list (option expr))
  : option (sym_state * list sidecond * list (option expr)) :=
  let vb := s_vb ss in
  let fb := c_fb C in
  let g r := sr_get (s_regs ss) r in
  let p := s_pc ss in
  let p4 := lit4 p in
  match i with
  | OpImm op rd rs imm =>
      Some (sset ss rd (sem_alu vb fb op (g rs) (ELit (bv_signed imm))) p4, [], rds)
  | ShiftImm op rd rs sh =>
      Some (sset ss rd (sem_alu vb fb op (g rs) (ELit (bv_unsigned sh))) p4, [], rds)
  | Op op rd rs1 rs2 =>
      Some (sset ss rd (sem_alu vb fb op (g rs1) (g rs2)) p4, [], rds)
  | OpImm32 rd rs imm =>
      Some (sset ss rd (sem_aluw vb fb ALU_ADD (g rs) (ELit (bv_signed imm))) p4, [], rds)
  | ShiftImm32 op rd rs sh =>
      Some (sset ss rd (sem_aluw vb fb op (g rs) (ELit (bv_unsigned sh))) p4, [], rds)
  | Op32 op rd rs1 rs2 =>
      Some (sset ss rd (sem_aluw vb fb op (g rs1) (g rs2)) p4, [], rds)
  | Mul op rd rs1 rs2 =>
      Some (sset ss rd (sem_md vb fb op (g rs1) (g rs2)) p4, [], rds)
  | Mul32 op rd rs1 rs2 =>
      Some (sset ss rd (sem_mdw vb fb op (g rs1) (g rs2)) p4, [], rds)
  | Lui rd imm =>
      Some (sset ss rd (ELit (Z.shiftl (bv_signed imm) 12)) p4, [], rds)
  | Auipc rd imm =>
      match p with
      | ELit pz => Some (sset ss rd (ELit (Z.shiftl (bv_signed imm) 12 + pz)) p4, [], rds)
      | _ => None
      end
  | Jal rd imm =>
      Some (sset ss rd p4 (mkAdd p (ELit (bv_signed imm))), [], rds)
  | Jalr rd rs1 imm =>
      let t := mkAdd (g rs1) (ELit (bv_signed imm)) in
      match t with
      | ELit z => Some (sset ss rd p4 (ELit (Z.land z (-2))), [], rds)
      | _ => if existsb (expr_eqb t) (c_rets C)
             then Some (sset ss rd p4 t, [SCJump t], rds)
             else Some (sset ss rd p4 (mkAnd vb fb t (ELit (-2))), [], rds)
      end
  | Load sz sgn rd rs imm =>
      if (match sz, sgn with SZ8, false => true | _, _ => false end) then None else
      let n := msize_bytes sz in
      let '(s, k) := lin (mkAdd (g rs) (ELit (bv_signed imm))) in
      let '(fl1, ra, scf) := note_flat (s_flat ss) s k (Z.of_nat n) in
      match lookup (c_ma C) fl1 (s_log ss) s k (Z.of_nat n) ra (s_dj ss) [] with
      | (LKStuck, _, _) => None
      | (LKHit delta w v, dj1, scd) =>
          let raw := mkZx vb fb (zbits sz) (mkShr vb fb v (8 * delta)) in
          let res := load_result vb sz sgn raw in
          Some (SS p4 (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) res)
                   (s_log ss) (s_next ss) vb fl1 dj1 (s_sok ss) (s_rd ss),
                scf ++ scd, rds)
      | (LKBase, dj1, scd) =>
          match rd_known (s_rd ss) s k n with
          | Some rv =>
              let raw := mkZx vb fb (zbits sz) rv in
              let res := load_result vb sz sgn raw in
              Some (SS p4 (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) res)
                       (s_log ss) (s_next ss) vb fl1 dj1 (s_sok ss) (s_rd ss),
                    scf ++ scd, rds)
          | None =>
          let '(rv, fresh, rds') := pick_read (c_av C) s k n (s_next ss) rds in
          let vb1 := if fresh then (s_next ss, 2 ^ zbits sz) :: vb else vb in
          let raw := mkZx vb1 fb (zbits sz) rv in
          let res := load_result vb1 sz sgn raw in
          Some (SS p4 (if bv_eqb rd 0 then s_regs ss else sr_upd (s_regs ss) (ridx rd) res)
                   (s_log ss) (if fresh then S (s_next ss) else s_next ss) vb1 fl1 dj1 (s_sok ss)
                   ((s, k, n, rv) :: s_rd ss),
                scf ++ SCRead s k n rv :: scd, rds')
          end
      end
  | Store sz rs1 rs2 imm =>
      let n := msize_bytes sz in
      let '(s, k) := lin (mkAdd (g rs1) (ELit (bv_signed imm))) in
      let '(fl1, ra, scf) := note_flat (s_flat ss) s k (Z.of_nat n) in
      let '(sok1, scs) :=
        if sok_known (s_sok ss) s k (Z.of_nat n) then (s_sok ss, [])
        else (RG s k (k + Z.of_nat n) :: s_sok ss, [SCStoreOk (RG s k (k + Z.of_nat n))]) in
      Some (SS p4 (s_regs ss) (SE s k n (g rs2) :: s_log ss) (s_next ss) vb fl1 (s_dj ss) sok1 (s_rd ss),
            scf ++ scs, rds)
  | _ => None
  end.


Fixpoint run (fuel : nat) (first : bool) (dirs : list bool) (rds : list (option expr))
             (ss : sym_state) (acc : list sidecond) : sym_state * list sidecond :=
  match fuel with
  | O => (ss, acc)
  | S f =>
      match s_pc ss with
      | ELit pz =>
          if negb first && existsb (Z.eqb pz) (c_stops C) then (ss, acc) else
          match fetch_word segs (Z_to_bv 64 pz) with
          | None => (ss, acc)
          | Some w =>
              if is_ecall w then (ss, acc) else
              match decode_any w with
              | None => (ss, acc)
              | Some (i, sz) =>
                  if negb (Z.eqb sz 4) then (ss, acc) else
                  match i with
                  | Branch c rs1 rs2 imm =>
                      match dirs with
                      | [] => (ss, acc)
                      | t :: dirs' =>
                          let a := sr_get (s_regs ss) rs1 in
                          let b := sr_get (s_regs ss) rs2 in
                          let '(a', b') :=
                            match c with
                            | BC_LT | BC_GE => (mkSx (s_vb ss) (c_fb C) 64 a, mkSx (s_vb ss) (c_fb C) 64 b)
                            | _ => (mkZx (s_vb ss) (c_fb C) 64 a, mkZx (s_vb ss) (c_fb C) 64 b)
                            end in
                          run f false dirs' rds
                            (SS (ELit (if t then pz + bv_signed imm else pz + 4))
                                (s_regs ss) (s_log ss) (s_next ss) (s_vb ss)
                                (s_flat ss) (s_dj ss) (s_sok ss) (s_rd ss))
                            (SCBr t c a' b' :: acc)
                      end
                  | _ =>
                      match step i ss rds with
                      | Some (ss', scs, rds') => run f false dirs rds' ss' (scs ++ acc)
                      | None => (ss, acc)
                      end
                  end
              end
          end
      | _ => (ss, acc)
      end
  end.

End Step.
End WithSegs.



Lemma ridx_inj : forall r r' : reg, ridx r = ridx r' -> r = r'.
Proof.
  intros r r' H. apply bv_eq. unfold ridx in H.
  pose proof (u5_range r). pose proof (u5_range r'). lia.
Qed.

Lemma nth_sr_upd : forall n sr e i,
  nth i (sr_upd sr n e) (ELit 0) = if Nat.eqb i n then e else nth i sr (ELit 0).
Proof.
  induction n as [|n IH]; intros sr e i.
  - destruct sr; destruct i; cbn; try reflexivity; destruct i; reflexivity.
  - destruct sr as [|h t]; destruct i as [|i]; cbn; try reflexivity.
    + rewrite IH. destruct (Nat.eqb i n); [reflexivity|]. destruct i; reflexivity.
    + apply IH.
Qed.

Lemma regs_ok_upd : forall E sr regs rd v e,
  regs_ok E sr regs -> zw (ed E e) = v ->
  regs_ok E (if bv_eqb rd 0 then sr else sr_upd sr (ridx rd) e)
            (if bv_eqb rd 0 then regs else regupd regs rd v).
Proof.
  intros E sr regs rd v e Hr Hv.
  destruct (bv_eqb rd 0) eqn:Hrd; [exact Hr|].
  assert (Hne : rd <> 0%bv).
  { intro Hc. subst rd. rewrite bv_eqb_refl in Hrd. discriminate. }
  intro r. unfold sr_get. destruct (bv_eqb r 0) eqn:Hr0.
  - assert (r = 0%bv) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd. destruct (Nat.eqb (ridx r) (ridx rd)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r.
      rewrite getr_same by exact Hne. exact (eq_sym Hv).
    + assert (Hrr : r <> rd).
      { intro Hc. subst r. rewrite Nat.eqb_refl in Hi. discriminate. }
      rewrite getr_other by exact Hrr.
      specialize (Hr r). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

Lemma regs_ok_pin : forall E sr regs (r : reg) e,
  regs_ok E sr regs -> getr regs r = zw (ed E e) ->
  regs_ok E (sr_upd sr (ridx r) e) regs.
Proof.
  intros E sr regs r e Hr Hv r'. unfold sr_get. destruct (bv_eqb r' 0) eqn:Hr0.
  - assert (r' = 0%bv) by (apply bv_eq; unfold bv_eqb in Hr0; lia).
    subst r'. unfold getr. rewrite Hr0. reflexivity.
  - rewrite nth_sr_upd. destruct (Nat.eqb (ridx r') (ridx r)) eqn:Hi.
    + apply Nat.eqb_eq in Hi. apply ridx_inj in Hi. subst r'. exact Hv.
    + specialize (Hr r'). unfold sr_get in Hr. rewrite Hr0 in Hr. exact Hr.
Qed.

Definition sr_id : list expr := map EVar (seq 0 32).
Definition vb_id : bounds := map (fun n => (n, 2 ^ 64)) (seq 0 32).

Definition mkE (regs : bvmap 5 word) (vals : list Z) (F1 : nat -> Z -> Z) (F2 : nat -> Z -> Z -> Z)
  : venv :=
  VEnv (fun n => if Nat.ltb n 32 then bv_unsigned (getr regs (Z_to_bv 5 (Z.of_nat n)))
                 else nth (n - 32) vals 0) F1 F2.

Lemma ridx_range : forall r : reg, (ridx r < 32)%nat.
Proof. intro r. unfold ridx. pose proof (u5_range r). lia. Qed.

Lemma ridx_roundtrip : forall r : reg, Z_to_bv 5 (Z.of_nat (ridx r)) = r.
Proof.
  intro r. apply bv_eq. unfold ridx. rewrite Z_to_bv_unsigned.
  pose proof (u5_range r). rewrite Z2Nat.id by lia. apply bv_wrap_small.
  change (bv_modulus 5) with 32. lia.
Qed.


Lemma nth_sr_id : forall n, (n < 32)%nat -> nth n sr_id (ELit 0) = EVar n.
Proof.
  intros n Hn. unfold sr_id.
  do 32 (destruct n as [|n]; [reflexivity|]). lia.
Qed.


Lemma blookup_vb_id : forall n b, blookup vb_id n = Some b -> b = 2 ^ 64 /\ (n < 32)%nat.
Proof.
  ltac2:(KReplay.run1z (kr_t_SymEx2 ()) [] "#%E4p%1p%2p%3p%4p'2g0000S10g000OS11g000mS12g001GS13Q11O1g001iS14g003FS15f1O2g004aS16Q11f0O2O3Q10Q12Q!sY&Q14Q15f0O2Q!sJ%2O2S17O3g005CS18!sR$1f!s6$^g006;S19g006YS1:g007>S1;O1O1S1<Q19Q1:!s%4!sE&=O1S1>O1S1?O1S1@!s<%AO2S1B!t>$7cS1Cf1g008;S1DQ!s%~Dg008ZS1E!tS%FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO2O2i201HpB1120f2!x#4Q1E!x$+1O2!ve$99S1e!w}&2Q1BO3Q1CQ1EQ1dO2S1fg009TS1g!sp,1!s1,3!s4$1f0f0f3i211on101121000!s'$000i221tpB0122Q17!tL%g00:1Q1<Q1AO!yY$hg00:PS1i!t&,hQ17f0O4O6g00:lS1jQ!t\$;WS1kg00<3S1l!yZ$@O1S1mO2S1ng00<QS1o!zu$1Q1Cg00=6S1pQ!sZ$=VS1q!uS$lg00>8S1r!sM$lO2Q1dQ1mQ!s7&!st$sO<g00>RS1tg00?2S1u!|D$?^S1vQ!s3&@>S1w!|^'@\S1x!s3'A:S1yg00A^S1z!s;'BIS1{g00BhS1|Q1|g00CHS1}g00ChS1~!v;%DSS20!th'g00E6S21Q!s9&mO2S22O4g00E]S23O7g00F=Q!t3&Q1}O2S24g00F_f!xu$rg00GQS25g00H1S26O!y2$!s6%Qf0f2O2Q26O3dg00I=!tG%f1O3O4S27i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1nf0i267__arith!s<$6O4O4!xs$0!#3X6Q1Df0O1O2S28!z^&3!#4+5!sC+5O2S29O3Q!#3x'6!zy,Df!s~$!{v$!{q&1!t@7Q!~-$!{v'4!t>%!{q'5!sv-!sO$!{v%2:Q!{qF6!{l5!{g&29!{?$!{M029!{M%Q1jQ2:Q1k!{;$;O!xY';Q!{6-Q!{1$Q1q!tf,!sS'!zx%!s4%!{6,sO<Q1t!zl$Q!zt&Q!zo&Q!zj&Q1y!yS,{Q!zV$Q1}Q!zL$!z4'!s~+21Q22O4Q23O7Q24Q27!y/%!x{%!xr&2;f0!xgJ!xj'1S2<O2S2=!wW&6!xo7!sC'8O2S2>!xo/9!ww0!xr$O1S2?!xwEF!xr+7!xr18!sy,F!xm&@!xmG9!xm=>!xm6>!xm-@!xK$<!xh&A!xh:F!sI$!x^%<!xYu<!xTLA!xTM2<O1S2BO2S2C!w5&9!xP7!sC';O2S2D!xP/<!xP/2?O1S2E!xLEG!xL+:!xL1;!su,G!xL&F!xLG<!xL=D!xL6D!xL-F!~;%g00I\S2G!#@z&2H!x^&I!x^:GQ2H!x^&2H!x^t!sy$!x^II!x^NBO1S2JO2S2K!wG&<!x^7!sC'>O2S2L!x^/?!x^0EO1S2M!x^EH!x^+=!x^1>!su,H!x^&N!x^G?!x^=L!x^6L!x^-N!#7s&=O1S2O!xT&P!xT:HQ2O!xT'O!xTuO!xTLP!xTNJO1S2QO2S2R!w=&?!xT7!sC'AO2S2S!xT/B!xT0MO1S2T!xTEI!xT+@!xT1A!su,I!xT&U!xTGB!xT=S!xT6S!xT-U!xT&2G!#L-,2VO1S2W!xa&X!xa:IQ2W!xa'W!xauW!xaLX!xaNQO1S2YO2S2Z!wJ&B!xa7!sC'DO2S2[!xa/E!xa0TO1S2\!xaEJ!xa+C!xa1D!su,J!xa&]!xaGE!xa=[!xa6[!xa-]!~7':Q!#7m,^O1S2_!xa&`!xa:JQ2_!xa'_!xau_!xaL`!xaNYO1S2aO2S2b!wJ&E!xa7!sC'GO2S2c!xa/H!xa0\O1S2d!xaEK!xa+F!xa1G!su,K!xa&e!xaGH!xa=c!xa6c!xa-e!~D,!xa-fO1S2g!xa&h!xa:KQ2g!xa'g!xaug!xaLh!xaNaO1S2iO2S2j!wJ&H!xa7!sC'JO2S2k!xa/K!xa0dO1S2l!xaEL!xa+I!xa1J!su,L!xa&m!xaGK!xa=k!xa6k!xa-m!~D'>O1S2n!xT&o!xT:LQ2n!xT'n!xTun!xTLo!xTNiO1S2pO2S2q!w=&K!xT7!sC'MO2S2r!xT/N!xT0lO1S2s!xTEM!xT+L!xT1M!su,!#Cr$S2t!xTGN!xT=r!xT6r!xT-t!#=U,=O1S2uO1S2v!x\&w!x\:MQ2v!x\'v!x\uv!x\Lw!x\NpO1S2xO2S2y!wE&N!x\7!sC'PO2S2z!x\/Q!x\0sO1S2{!x\EN!x\+O!x\1P!su,N!x\&|!x\GQ!x\=z!x\6z!x\-|!#=P,VO1S2}O1S2~!x\%30!x\:NQ2~!x\'~!x\u~!x\K30!x\NxO1S31O2S3!wE'Q!x\6!sC+SO2S33!x\/T!x\0{O1S34!x\EO!x\+R!x\1S!su,O!x\%35!x\GT!x\<33!x\533!x\,35!#=K,VO1S36O1S37!x\&8!x\:OQ37!x\&37!x\t!sy$!x\I8!x\M31O1S39O2S3:!wE&T!x\7!sC'VO2S3;!x\/W!x\/34O1S3<!x\EP!x\+U!x\1V!su,P!x\&=!x\GW!x\=;!x\6;!x\-=!~:-^O1S3>O1S3?!x\&@!x\:PQ3?!x\'?!x\u?!x\L@!x\N9O1S3AO2S3B!wE&W!x\7!sC'YO2S3C!x\/Z!x\0<O1S3D!x\EQ!x\+X!x\1Y!su,Q!x\&E!x\GZ!x\=C!x\6C!x\-E!~:-!x\$FO1S3G!x\&H!x\:QQ3G!x\'G!x\uG!x\LH!x\NAO1S3IO2S3J!wE&Z!x\7!sC'\O2S3K!x\/]!x\0DO1S3L!x\ER!x\+[!x\1\!su,R!x\&M!x\G]!x\=K!x\6K!x\-M!~:-fO1S3NO1S3!#_9%3!#_9:RQ3!#_9&3!#_9t3!#_9K3!#_9M3IO1S3QO2S3!#^t&]!x\7!sC'_O2S3!#_9/`!x\0LO1S3!#_9ES!x\+^!x\1_!su,S!x\&!#_9G`!x\=!#_953!#_9,3!#_9,!x\%VO1S3!#_4%3!#_4:SQ3!#_4&3!#_4t3!#_4K3!#_4M3QO1S3YO2S3!#^o&`!x\7!sC'bO2S3!#_4/c!x\0TO1S3!#_4ET!x\+a!x\1b!su,!yK%S3!#_4Gc!x\=!#_453!#_4,3!#_4'?O1S3^!xT&_!xT:TQ3^!xT'^!xTu^!xTL_!xTNYO1S3`O2S3a!w=&c!xT7!sC'eO2S3b!xT/f!xT0\O1S3c!xTEU!xT+d!xT1e!su,U!xT&d!xTGf!xT=b!xT6b!xT-d!#Sn,>O1O1S3e!xY&f!xY:UQ3e!xY'e!xYue!xYLf!xYN`O1S3gO2S3h!wB&f!xY7!sC'hO2S3i!xY/i!xY0cO1S3j!xYEV!xY+g!xY1h!su,V!xY&k!xYGi!xY=i!xY6i!xY-k!#=C,u!xY%l!xY&m!xY:VQ3l!xY'l!xYul!xYLm!xYNgO1S3nO2S3o!wB&i!xY7!sC'kO2S3p!xY/l!xY0jO1S3q!xYEW!xY+j!xY1k!su,W!xY&r!xYGl!xY=p!xY6p!xY-r!#=@,!xY&s!xY&t!xY:WQ3s!xY's!xYus!xYLt!xYNnO1S3uO2S3v!wB&l!xY7!sC'!y'$w!xY/o!xY0qO1S3x!xYEX!xY+m!xY1n!su,X!xY&y!xYGo!xY=w!xY6w!xY-y!~4-}!xY%z!xY&{!xY:XQ3z!xY'z!xYuz!xYL{!xYNuO1S3|O2S3}!wB&o!xY7!sC'qO2S3~!xY/r!xY0xO1S40!xYEY!xY+p!xY1q!su,Y!xY%41!xYGr!xY=~!xY6~!xY,41!~4-!xY%42!xY%43!xY:YQ42!xY&42!xYt!sy$!xYH43!xYN|O1S44O2S45!wB&r!xY6!sC+tO2S46!xY/u!xY/40O1S47!xYEZ!xY+s!xY1t!su,Z!xY&8!xYGu!xY<46!xY546!xY-8!~4,36!xY%9!xY&:!xY:ZQ49!xY'9!xYu9!xYL:!xYM44O1S4;O2S4<!wB&u!xY7!sC'wO2S4=!xY/x!xY07O1S4>!xYE[!xY+v!xY1w!su,[!xY&?!xYGx!xY==!xY6=!xY-?!~4,!xY'@!xY&!$DX:[Q4@!xY'@!xYu@!xYL!$DXM4;O1S4BO2S4!$D;&x!xY7!sC'zO2S4!$DX/{!xY0>O1S4!$DXE\!xY+y!xY1z!su,!#TH$S4!$DXG{!xY=!$DX54!$DX,4F!~4-!#N'$4!#dH%4!#dH:\Q4!#dH&4!#dHt4!#dHK4!#dHM4BO1S4IO2S4!#d'&{!xY7!sC'}O2S4!#dH/~!xY0EO1S4!#dHE]!xY+|!xY1}!su,]!xY&!#dHG~!xY=!#dH54!#dH,4M!~4-!xY&N!xY&O!xY:]Q4N!xY'N!xYuN!xYLO!xYNIO1S4PO2S4Q!wB&~!xY7!sC&p+01AO2S4R!x\-p+01!$D^/4LO1S4S!x_E^!x_'p+01!$Da0!t8$!s{,^!xe&T!xeF!t^$!xh=R!xh6R!xh-T!~C-F!xh%U!xh&V!xh:^Q4U!xh'U!xhuU!xhLV!xhNPO1S4WO2S4X!wK,!$Db6!sF/DO2S4Y!xk2!$Dh/4SO1S4Z!xkE_!xk/C!xk4!$Dn,_!xk&[!xkJ!$Dq<4Y!xk6Y!xk-[!~U-!xk&\!xk&]!xk:_Q4\!xk'\!xku\!xkL]!xkNWO1S4^O2S4_!wK,!$Dl6!sF/GO2S4`!xk2!$Dr/4ZO1S4a!xkE`!xk/F!xk4!$Dx,`!xk&b!xkJ!$D{<4`!xk6`!xk-b!~X-N!xk%c!xk&d!xk:`Q4c!xk'c!xkuc!xkLd!xkN^O1S4eO2S4f!wK,!$Dv6!sF/JO2S4g!xk2!$D|/4aO1S4h!xkEa!xk/I!xk4!$E&,!y`%S4i!xkJ!$E,<4g!xk6g!xk-i!~X-!xk&j!xk&k!xk:aQ4j!xk'j!xkuj!xkLk!xkNeO1S4lO2S4m!wK,!$E56!sF/MO2S4n!xk2!$E;/4hO1S4o!xkEb!xk/L!xk4!$EA,b!xk&p!xkJ!$ED<4n!xk6n!xk-p!~X-V!xk%q!xk&r!xk:bQ4q!xk'q!xkuq!xkLr!xkNlO1S4sO2S4t!wK,!$ED6!sF/PO2S4u!xk2!$EJ/4oO!$x%Ec!xh/O!xh4!$EM,!#w&$S4v!xhJ!$EP<4u!xh6u!xh-v!~U-!xh&w!xh&x!xh:cQ4w!xh'w!xhuw!xhLx!xhNs!$|C+!vP$O!%,>$JA!sR'g00J]!v}-!s-'p-0f0g00K?S4yg00K\!w35i271e!tO$7g00L8!t6,RO2f0O6Q!sa$LT!yY0!$EP,D!s%~1Df2O1!s$a!{C&f0O2i282H!w>%8!w:%i291n!s1$9f0O1n0112901020111!s;&!sP%!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sKZi2:1b!s1$:!sV%o").
Qed.


Section Sound.
Variable segs : list Segment.


Lemma length_Z_to_le_bytes' : forall n z, length (Z_to_le_bytes n z) = n.
Proof. apply length_Z_to_le_bytes. Qed.

Lemma bytes_le_to_Z_of_Z : forall n z,
  bytes_le_to_Z (Z_to_le_bytes n z) = z mod 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|n IH]; intro z.
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH, Z_to_bv_unsigned.
    unfold bv_wrap. change (bv_modulus 8) with (2 ^ 8).
    replace (8 * Z.of_nat (S n)) with (8 * Z.of_nat n + 8) by lia.
    apply Z.bits_inj'. intros i Hi.
    rewrite Z.lor_spec, Z.shiftl_spec by lia.
    rewrite (testbit_mod_pow2 z 8 i) by lia.
    rewrite (testbit_mod_pow2 z (8 * Z.of_nat n + 8) i) by lia.
    destruct (Z.ltb_spec i 8).
    + rewrite (Z.testbit_neg_r _ (i - 8)) by lia.
      replace (i <? 8 * Z.of_nat n + 8) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite orb_false_r. reflexivity.
    + rewrite (testbit_mod_pow2 (Z.shiftr z 8) (8 * Z.of_nat n) (i - 8)) by lia.
      rewrite Z.shiftr_spec by lia. replace (i - 8 + 8) with i by lia. cbn [orb].
      destruct (Z.ltb_spec (i - 8) (8 * Z.of_nat n)); destruct (Z.ltb_spec i (8 * Z.of_nat n + 8));
        try reflexivity; lia.
Qed.

Lemma skipn_Z_to_le_bytes : forall d w z, (d <= w)%nat ->
  skipn d (Z_to_le_bytes w z) = Z_to_le_bytes (w - d) (z / 2 ^ (8 * Z.of_nat d)).
Proof.
  induction d as [|d IH]; intros w z Hd.
  - cbn [skipn]. rewrite Nat.sub_0_r. replace (8 * Z.of_nat 0) with 0 by lia.
    rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
  - destruct w as [|w]; [lia|]. cbn [Z_to_le_bytes skipn Nat.sub].
    rewrite IH by lia. f_equal. rewrite Z.shiftr_div_pow2 by lia.
    rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia).
    rewrite <- Z.pow_add_r by lia. f_equal. f_equal. lia.
Qed.

Lemma firstn_Z_to_le_bytes : forall n w z, (n <= w)%nat ->
  firstn n (Z_to_le_bytes w z) = Z_to_le_bytes n z.
Proof.
  induction n as [|n IH]; intros w z Hn; [reflexivity|].
  destruct w as [|w]; [lia|]. cbn [Z_to_le_bytes firstn]. f_equal. apply IH. lia.
Qed.

Lemma Z_to_le_bytes_mod64 : forall (n : nat) z, (n <= 8)%nat ->
  Z_to_le_bytes n (z mod 2 ^ 64) = Z_to_le_bytes n z.
Proof.
  intros n z Hn.
  rewrite <- (Z_to_le_bytes_mod n (z mod 2 ^ 64)), <- (Z_to_le_bytes_mod n z).
  f_equal. apply mod_mod_le. lia.
Qed.

Lemma word_to_le_bytes_zw : forall (n : nat) z, (n <= 8)%nat ->
  word_to_le_bytes n (zw z) = Z_to_le_bytes n z.
Proof.
  intros n z Hn. unfold word_to_le_bytes. rewrite u_zw. apply Z_to_le_bytes_mod64. exact Hn.
Qed.

Lemma subread_value : forall n d w z, (d + n <= w)%nat ->
  bytes_le_to_Z (firstn n (skipn d (Z_to_le_bytes w z)))
  = (z / 2 ^ (8 * Z.of_nat d)) mod 2 ^ (8 * Z.of_nat n).
Proof.
  intros n d w z H.
  rewrite skipn_Z_to_le_bytes, firstn_Z_to_le_bytes, bytes_le_to_Z_of_Z by lia.
  reflexivity.
Qed.


Lemma mem_denot_grows : forall E base log, mem_grows base (mem_denot E base log).
Proof.
  intros E base log. induction log as [|[s k w v] rest IH]; cbn [mem_denot].
  - apply mem_grows_refl.
  - eapply mem_grows_trans; [exact IH | apply wbytes_grows].
Qed.

Lemma rdn_sub : forall k n (a : word) mem bs m,
  rdn segs mem a n = Some bs -> (k + m <= n)%nat ->
  rdn segs mem (a + nat_to_word k)%bv m = Some (firstn m (skipn k bs)).
Proof.
  induction k as [|k IH]; intros n a mem bs m H Hk.
  - rewrite word_add_0. cbn [skipn]. apply (rdn_firstn segs mem n a bs m H). lia.
  - destruct n as [|n]; [lia|]. cbn [rdn] in H.
    destruct (match mem a with Some b => Some b | None => seg_rom segs a end)
      as [b|] eqn:Eb; [|discriminate].
    destruct (rdn segs mem (a + 1)%bv n) as [rest|] eqn:Er; [|discriminate].
    injection H as <-. cbn [skipn].
    replace (a + nat_to_word (S k))%bv with (a + 1 + nat_to_word k)%bv
      by (rewrite word1_nat, nat_to_word_add_merge; reflexivity).
    apply (IH n (a + 1)%bv mem rest m Er). lia.
Qed.

Lemma zw_add_nat : forall a (d : nat),
  zw (a + Z.of_nat d) = (zw a + nat_to_word d)%bv.
Proof.
  intros a d. unfold zw, nat_to_word. apply bv_eq.
  rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap. rewrite two64.
  rewrite <- Zplus_mod. reflexivity.
Qed.

Lemma rdn_wbytes_sub : forall m a w z (d n : nat),
  0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> (d + n <= w)%nat ->
  rdn segs (wbytes m (zw a) (Z_to_le_bytes w z)) (zw (a + Z.of_nat d)) n
  = Some (firstn n (skipn d (Z_to_le_bytes w z))).
Proof.
  intros m a w z d n Ha Hw Hdn.
  destruct w as [|w'].
  { assert (d = 0%nat) by lia. assert (n = 0%nat) by lia. subst. reflexivity. }
  rewrite zw_add_nat.
  eapply rdn_sub; [|exact Hdn].
  pose proof (rdn_wbytes_hit segs (Z_to_le_bytes (S w') z) m (zw a)) as H.
  rewrite length_Z_to_le_bytes' in H. apply H. rewrite u_zw_small by lia. lia.
Qed.


Lemma find_hull_s : forall fl s r, find_hull fl s = Some r -> r_s r = s.
Proof.
  induction fl as [|r' rest IH]; intros s r H; cbn in H; [discriminate|].
  destruct (expr_eqb (r_s r') s) eqn:He.
  - injection H as <-. apply expr_eqb_eq. exact He.
  - exact (IH _ _ H).
Qed.

Lemma find_hull_In : forall fl s r, find_hull fl s = Some r -> In r fl.
Proof.
  induction fl as [|r' rest IH]; intros s r H; cbn in H; [discriminate|].
  destruct (expr_eqb (r_s r') s); [injection H as <-; left; reflexivity | right; exact (IH _ _ H)].
Qed.

Lemma expr_eqb_refl : forall e, expr_eqb e e = true.
Proof.
  assert (A : forall o, aluop_eqb o o = true) by (intros []; reflexivity).
  assert (M : forall o, mulop_eqb o o = true) by (intros []; reflexivity).
  induction e; cbn [expr_eqb]; rewrite ?Z.eqb_refl, ?Nat.eqb_refl, ?A, ?M;
    rewrite ?IHe, ?IHe1, ?IHe2, ?IHe3; reflexivity.
Qed.

Lemma find_replace_same : forall fl r, find_hull (replace_hull fl r) (r_s r) = Some r.
Proof.
  induction fl as [|r' rest IH]; intro r; cbn.
  - rewrite expr_eqb_refl. reflexivity.
  - destruct (expr_eqb (r_s r') (r_s r)) eqn:He; cbn.
    + rewrite expr_eqb_refl. reflexivity.
    + rewrite He. apply IH.
Qed.

Lemma find_replace_other : forall fl r s,
  expr_eqb (r_s r) s = false -> find_hull (replace_hull fl r) s = find_hull fl s.
Proof.
  induction fl as [|r' rest IH]; intros r s He; cbn.
  - rewrite He. reflexivity.
  - destruct (expr_eqb (r_s r') (r_s r)) eqn:He'; cbn.
    + rewrite He. apply expr_eqb_eq in He'. rewrite He'. rewrite He. reflexivity.
    + destruct (expr_eqb (r_s r') s); [reflexivity | apply IH; exact He].
Qed.

Lemma Forall_replace : forall (P : region -> Prop) fl r,
  Forall P fl -> P r -> Forall P (replace_hull fl r).
Proof.
  induction fl as [|r' rest IH]; intros r Hfl Hr; cbn.
  - constructor; [exact Hr | constructor].
  - inversion Hfl; subst. destruct (expr_eqb (r_s r') (r_s r)).
    + constructor; assumption.
    + constructor; [assumption | apply IH; assumption].
Qed.

Lemma note_flat_sound : forall base E fl s k n fl1 ra scf,
  note_flat fl s k n = (fl1, ra, scf) ->
  0 <= n ->
  Forall (flat_ok E) fl ->
  scs_denot segs base E scf ->
  Forall (flat_ok E) fl1
  /\ find_hull fl1 s = Some ra /\ r_s ra = s /\ r_lo ra <= k /\ k + n <= r_hi ra
  /\ flat_ok E ra
  /\ (forall s' k' n', hull_covers fl s' k' n' -> hull_covers fl1 s' k' n').
Proof.
  intros base E fl s k n fl1 ra scf Hnf Hn Hfl Hsc. unfold note_flat in Hnf.
  destruct (find_hull fl s) as [r|] eqn:Hf.
  - pose proof (find_hull_s _ _ _ Hf) as Hrs.
    assert (Hr : flat_ok E r).
    { apply find_hull_In in Hf. rewrite Forall_forall in Hfl. exact (Hfl _ Hf). }
    destruct ((r_lo r <=? k) && (k + n <=? r_hi r)) eqn:Hin.
    + injection Hnf as <- <- <-. apply andb_prop in Hin as [H1 H2].
      apply Z.leb_le in H1. apply Z.leb_le in H2.
      split; [exact Hfl|]. split; [exact Hf|]. split; [exact Hrs|]. split; [exact H1|].
      split; [exact H2|]. split; [exact Hr|]. intros s' k' n' Hc; exact Hc.
    + injection Hnf as <- <- <-.
      pose proof (Forall_inv Hsc) as Hx. cbn [sc_denot] in Hx. unfold flat_ok in Hx. cbn [r_s r_lo r_hi] in Hx.
      unfold flat_ok in Hr. rewrite Hrs in Hr.
      assert (Hr' : flat_ok E (RG s (Z.min (r_lo r) k) (Z.max (r_hi r) (k + n)))).
      { unfold flat_ok; cbn [r_s r_lo r_hi]. lia. }
      split; [apply Forall_replace; [exact Hfl | exact Hr']|].
      split; [exact (find_replace_same fl (RG s _ _))|].
      split; [reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|].
      split; [exact Hr'|].
      intros s' k' n' (r0 & Hf0 & Hlo & Hhi).
      destruct (expr_eqb s s') eqn:Hss.
      * apply expr_eqb_eq in Hss. subst s'. rewrite Hf in Hf0. injection Hf0 as <-.
        exists (RG s (Z.min (r_lo r) k) (Z.max (r_hi r) (k + n))).
        split; [exact (find_replace_same fl (RG s _ _)) | cbn; lia].
      * exists r0. split; [|lia].
        rewrite (find_replace_other fl (RG s _ _) s') by exact Hss. exact Hf0.
  - injection Hnf as <- <- <-.
    pose proof (Forall_inv Hsc) as Hx. cbn [sc_denot] in Hx.
    split; [constructor; [exact Hx | exact Hfl]|].
    split; [cbn; rewrite expr_eqb_refl; reflexivity|].
    split; [reflexivity|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [exact Hx|].
    intros s' k' n' (r0 & Hf0 & Hlo & Hhi). exists r0. split; [|lia].
    cbn. destruct (expr_eqb s s') eqn:Hss; [|exact Hf0].
    apply expr_eqb_eq in Hss. subst. rewrite Hf in Hf0. discriminate.
Qed.


Lemma in_region_sound : forall r s k n,
  in_region r s k n = true -> r_s r = s /\ r_lo r <= k /\ k + n <= r_hi r.
Proof.
  intros r s k n H. unfold in_region in H.
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply expr_eqb_eq in H1. apply Z.leb_le in H2. apply Z.leb_le in H3. auto.
Qed.

Lemma dj_known_sound : forall E dj a b,
  Forall (dj_ok E) dj -> dj_known dj a b = true -> r_lo a <= r_hi a -> r_lo b <= r_hi b ->
  dj_ok E (a, b).
Proof.
  intros E dj a b Hdj. induction dj as [|[x y] rest IH]; intros H Ha Hb; cbn [dj_known] in H.
  - discriminate.
  - inversion Hdj as [|p l Hxy Hrest]; subst.
    apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|].
    + apply andb_prop in H as [H1 H2].
      apply in_region_sound in H1 as (S1 & L1 & U1). apply in_region_sound in H2 as (S2 & L2 & U2).
      unfold dj_ok in Hxy |- *. rewrite <- S1, <- S2. lia.
    + apply andb_prop in H as [H1 H2].
      apply in_region_sound in H1 as (S1 & L1 & U1). apply in_region_sound in H2 as (S2 & L2 & U2).
      unfold dj_ok in Hxy |- *. rewrite <- S1, <- S2. lia.
    + exact (IH Hrest H Ha Hb).
Qed.

Lemma rdn_wbytes_skip : forall m (a a' : Z) (bs : list byte) (n : nat),
  0 <= a -> a + Z.of_nat n <= 2 ^ 64 ->
  0 <= a' -> a' + Z.of_nat (length bs) <= 2 ^ 64 ->
  (a + Z.of_nat n <= a' \/ a' + Z.of_nat (length bs) <= a) ->
  rdn segs (wbytes m (zw a') bs) (zw a) n = rdn segs m (zw a) n.
Proof.
  intros m a a' bs n Ha Han Ha' Hbs Hd.
  destruct n as [|n']; [reflexivity|].
  destruct bs as [|b bs']; [reflexivity|].
  cbn [length] in Hbs, Hd.
  apply rdn_wbytes_out; rewrite ?u_zw_small; cbn [length]; lia.
Qed.

Lemma lookup_acc : forall ma fl log s k n ra dj acc res dj1 acc1,
  lookup ma fl log s k n ra dj acc = (res, dj1, acc1) ->
  exists pre, acc1 = pre ++ acc.
Proof.
  intros ma fl log. induction log as [|[s' k' w v] rest IH]; intros s k n ra dj acc res dj1 acc1 Hl.
  { cbn in Hl. injection Hl as <- <- <-. exists []. reflexivity. }
  cbn [lookup] in Hl.
  destruct (expr_eqb s s').
  - destruct ((k' <=? k) && (k + n <=? k' + Z.of_nat w)).
    + injection Hl as <- <- <-. exists []. reflexivity.
    + destruct ((k + n <=? k') || (k' + Z.of_nat w <=? k)).
      * exact (IH _ _ _ _ _ _ _ _ _ Hl).
      * injection Hl as <- <- <-. exists []. reflexivity.
  - destruct (may_alias ma s s'). { injection Hl as <- <- <-. exists []. reflexivity. }
    destruct (find_hull fl s') as [rb|]. 2: { injection Hl as <- <- <-. exists []. reflexivity. }
    destruct (dj_known dj ra rb).
    + exact (IH _ _ _ _ _ _ _ _ _ Hl).
    + destruct (IH _ _ _ _ _ _ _ _ _ Hl) as [pre Hpre]. exists (pre ++ [SCDisj ra rb]).
      rewrite <- app_assoc. exact Hpre.
Qed.

Lemma scs_denot_app : forall base E l1 l2,
  scs_denot segs base E (l1 ++ l2) <-> scs_denot segs base E l1 /\ scs_denot segs base E l2.
Proof. intros. unfold scs_denot. apply Forall_app. Qed.

Lemma lookup_sound : forall base E ma fl log s k (n : nat) ra dj acc res dj1 acc1,
  lookup ma fl log s k (Z.of_nat n) ra dj acc = (res, dj1, acc1) ->
  scs_denot segs base E acc1 ->
  Forall (dj_ok E) dj ->
  Forall (flat_ok E) fl ->
  log_hulled fl log ->
  Forall (entry_flat E) log ->
  r_s ra = s -> r_lo ra <= k -> k + Z.of_nat n <= r_hi ra -> flat_ok E ra ->
  Forall (dj_ok E) dj1 /\ scs_denot segs base E acc /\
  match res with
  | LKBase => rdn segs (mem_denot E base log) (zw (ed E s + k)) n
              = rdn segs base (zw (ed E s + k)) n
  | LKHit delta w v =>
      0 <= delta /\ delta + Z.of_nat n <= Z.of_nat w /\
      rdn segs (mem_denot E base log) (zw (ed E s + k)) n
      = Some (firstn n (skipn (Z.to_nat delta) (Z_to_le_bytes w (ed E v))))
  | LKStuck => True
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_SymEx2 ()) [] "#'q3p%1p%2p%3p%4p%5p%6p%7p'2p'3g00M3S10g00MVS11g006YS12Q!s%1g007>S13O1O1S14O1S15O1!s4%6O1S17O1g001GS18Q10Q11Q!sG%S19O1pB1000S1:g00N4S1;g00?^S1<g00OPS1=g00P0S1>Q1>O2O1Q!s@$QLS1?!s3'RjS1@!t2$THQ1@Q1<Q1@O1Q1>g000OS1Ag0!t2$BQ1?!sD$=!s/$?O2S1CO1S1D!so%TjS1E!so$VJS1FQ!s>$Q!s9&0mS1G!sa$=Q!sB$O2S1H!sG'O2S1Ig00WhS1Jf<f;f9f8f7g00=6S1Kf6O1f5f4f3O9g00YDS1LQ!sd,Q1L!sz%f2f1O4f0O4S1MO3g00YdS1Np,4segsf?f>f1O4g00[CS1OQ1Cg00[dS1Pf?O1f6O3Q1OQ1?g00]?S1Qf@O1f>!sn$^\S1Rf?f=O2!sJ$@g00`<S1SfB!sJ%Q1G!vP%a\S1Tf;!s<%S1Ug00c5S1Vg00cQS1Wf<!sA$2S1XQ!s<$dkS1Yf?Q1Kf>O1O2g00eHS1Zf=!v6%[Q1QfFf>!s@$5CS1\!tP$CQ1PfGO1f;O3Q1\Q!u],HfGf=O4Q1Fp-0f<g00K\S1]!sK$Vg00<3S1^f2O2S1_!s;%Q1Yf2Q1KfCO1O!s/$1!tJ%`!uM$8!w/$9O1S1aO1S1bg00fbS1c!t@&g00h6S1dfJfKfF!vN$iUS1eQ1Yg00jmS1ffJfEO2fDO2O1fC!wJ$4aS1gQ1ag00lES1hQ19fCg00ldS1iQ19g00mBS1jf2!yW$mbS1kf1Q!sr$0O2O2O3O3!s+$2O2!tv$bQ!ta+Q1dfGfHfCO3Q!tW$Q1ffGfBO2fAO2O1S1lf@O4!sW,fHQ!s9%O3i203resi215deltai221wi231vn01120000300311211221230!t]$!}A%!s+Yi244acc1pB1124i253dj!s3%5!s+$0i263acc!s3$6i272dj!s2$7i282ra!s2$8i291n!s1$9i2:1k!s1$:i2;1s!s1$;i2<3logpB012<Q1>Q1AQ!~5&!}b+Q!}p0!vv$IQ1Jf;f:g00>RS1m!~~$f8f7Q!}Q1Q1MO3!zG->f=f1O4!zm,>!|t/Q1Q!},$=O3Q1Rf>Q!t#&!|p'Q1SfAO1!s=+3Q1UQ1XQ!{w%E!{w&9TS1n!tq$!u#'IQ1=!~{0!s-%f0f0i2=1pi2>1ln200112=00012012=12>i2?1e!v:$?S1oQ!#3i8g00n_S1pf>O4!|t%!#488<f;O4f:O4f9O6!vd$!tU&=f:O3Q!u&&D!t}6Df0!#5{'Q1Df1f0!t|3>12>!u87!u3'q!td:Q1pf?O4f>!u-==f<O4!u2&!u-%Df?f<!u%,F!u%6F!u%0Ff1f1!u%Sr!u%>@O4f?!u%=>f=O4!u,&!u%%FQ!wg$3!s3,?O3g00JAS1s!s8%!s+$!uT$Cf@!sP&!wh&!s7$S1tQ!#6h-MO1fB!#6h2NfMfDO4S1u!#6k%2Q!#6f%!#6W2J!#6W/!#4\6PfQ!{Q/!#4b&PfLO2fKO2O1fJO4Q1gQ1aQ!#6+$JQ1iQ19Q!#5z$Q!#5u&P!#5uHMfN!t?7MfIO2fH!#5{$vfG!#5{/NQ!s9%S1wO3S1x!#5gM0120!w8&Bf?O3Q1s!wD$!xR$!w251!w2&uQ1xO2S1y!sv,0125!wv/!su,!x/'!y:,!wq00O4!t60NO1fF!xB3OfNfEO4!vP7NfO!vP7NfJO2fI!vP%zfH!vP0OQ!s9%!wN%i2@3Hs!#7m$@!u@$4!tI-MfL!#;b%99S1{!v/1EO3Q1yf>Q1{!v4%f0g00>8S1|!tw$wO2O4O4!s{$@f@f0f>O7i2A1H!s9$Af@f0O6!s260O1pB2!s0:i2B3Hra!sQ$Bi2C3Hhi!s3$Ci2D3Hlo!s3$Di2E4Hras!s4$Ei2F3Hef!s3$Fi2G3Hhl!s3$Gi2H3Hf!s3%Hi2I3Hdj!s3$I!u-%i2J2H!sE%J!v=%!s+$5!s+$!xi%!u,%7!s+$8!s+$9!s+$:!s+$;Q1@!#FC0!#;&N>f=!#EO$!#:wAAf@!#:w0A!#:w2BO1!#3]$RfA!#Dc+Q1SfD!#D^&!#:k,Hf>O2!zY0I!#C_6JfI!#C_-!#3r0`!zp7LfM!{H%!zj'L!#Be0!#3U/C!#3U8L!#3UHIfJ!#BL0I!#BL-}!#BL1JQ!s9%O3!#B2{!#B&$!#A{-!#At$!#An$!#Ah$!#Ac$!#A^$!#AY$!yHR?f>g010=S1~Q1@f;f:O3!yWFBfA!yW1B!yW3CO1fA!yW%BQ!t'%?f>O3!ya/!tX$!sA$@f?O3!yk2I!yk4J!yk7KfJ!ykRMfN!tE&HfG!tE%!#93+!yuTM!yuIJfK!tC&EfD!tC1J!z#-20!z#2KQ!s9%!z#~!z#Y!sb->f0!z5->!#4kYEfD!#4kGHfG!z:1H!z:3IO1fG!z:%H!#4k0K!#4k5O!y~4P!y~7QfP!y~RSfT!#4k0S!ytUS!ytIPfQ!#4k0P!yj/1!yj2QQ!s9%!#4k~!#4k~!#4k&FfE!|b%g010]S22f>f=!#L$'!#4vFIfH!yb1I!yb3JO1fH!yb%I!t;%Q22fBfAf@!#KQ%!#5%/L!#5%&Q22fC!sN%O4!#545P!#Of$12;S23!sc&QO1Q22!{G$FfEO4S24fDf4O5!sC$Q24!sX%ZS25!sX&R!sX%I!sZ%O4fEf5O5!t],R!#BW%!t1&@g013>S26fRg014_S27f0O1g0168S28f0O1Q1Kg017Qf0O1O1S29!#Bq%?S2:Q22fJ!t;%O4S2;fFf7O5Q2:Q2;O1Q!td&@Q26fSQ!t%%Q!s|&!sn/<Q22fK!sp%O4fGf8!u%+2<!}o%s!xx$TfC!#3L%!#KR$^!{C&Vf0O2S2=Q1WfDO1!{{%VQ1YQ2=Q1Z!s:%g005^g006;S2>Q12Q!#c%%2?Q2>Q16O1S2@O2S2A!{R%012?f4!uI$6!t?3UfFO2S2BQ1W!#\Q$!t?,BQ1Z!#\e%!sp%g018jS2C!#:|$!sk%KfE!sH%C!y7%!s<'L!tw%19OQ2?Q!t]%Dg00;WS2EQ1^Q2?!t8&^!sD$Q!s<&A!}S1S2F!sK'?O2S2GQ1]g01:7!s|%f1O3pB0000i2K2H!#G3$KS2HQ!sP$!sa'!s{/!sF$I!}B$!s%/~g00?2S2Jg01:[S2Kg01;GS2LQ1Ag01<0S2M!s1$08;S2NQ!s%$g008ZS2O!wD%PO1S2QO2S2RQ!s^$Q!sY$Q2PO2S2S!s4'OO2S2TO3S2UO3g01<YS2VO2S2WQ1~Q2JQ2K!se1NQ2QO1S2XO2S2Y!sB4OO1O2S2ZQ!s{%[O3Q2VO2Q1mQ2JO1!}U%<!s2$g01=ES2\!sa$\!uP%=cS2]Q1Af4O2S2^f2g00@>S2_Q1AO1O4S2`f1!sT%Q!sO%5O2f3Q!sG-aO4S2bg00@\S2c!s=$g01>AS2dg00A^S2e!s;&0BIS2fg00BhS2gQ2gg00CHS2hg01>eS2iQ!sQ&Q2fQ!sG$Q2hg00A:S2j!sB:ChS2k!wa%DSS2l!x=$^O2S2mg01?IS2ng01@0S2o!uh%@SS2p!sL$3O2S2qQ!s4&!uw$rO3S2sO4g00E]S2tO7Q!tH9Q!tC$Q!s{$Q!sk'g00I\S2u!}K/vO2S2wO3Q!tV$A6!sV$!tt$!{i%7O3S2xO4Q2tO7O7g00J]S2yQ2gO1Q2d!tJ9!taF!uK%!tV&2S2z!s9&2u!s9+{O3S2|Q2nQ2w!tO&Q!tH`r!sr$z!sr4i!srVm!sr$!v}+zO3S2}!t$&S2~!uzH}Q!uZ$30!sr$!w''S31O7O8O8O8g00F=!sn,hO2S32g00F_f0f2Q1|g00GQS33g00H1S34!#@3$!s6%Qf0f2O2Q34O3dg00I=!z:%f1O3O4S35i2L4__ffpB212Li2M8__varmap!s8$Mi2N5__wit!s5$Ni2O4__x1pB012Oi2P4__x!#7f$Pi2Q4__x3!s4$Qi2R4__x!#9n$Ri2S4__x!#T9$SQ!#512!#8?+f0f3!#80+f0f4!#8&'!#^P&f3O2S36f5!s9$f5f3!#Dp%!si'3f4O2S37!#8v'37f5O2S38!sp&!#Ah9O!s+$P!s+$Q!s+$R!s+$Sf0Q1ZfIO1Q1W!s,%KfJO1fKQ1ff[fLO2S39f5f;f<O8i2T7__arith!vR$Ti2U6__sat2!s6$Ui2V!s6%3!s6$Vi2W5cstr0!s5$Wi2X4cstr!s4$X!s+$B!#;Y/2BfEO2S3:!uV,:Q1K!#<g$!#;N+AYS3;fGfMO2Q33Q1|Q33f0O2S3<!y6%Q3;fHfNO2f0O3!sI$!s<'JfP!s<&!#Ct$33Q1If1!s-%g01C7S3=g01CUS3>fPfJO2Q3>Q1YfJQ1KfI!}q$3?Q1YfPQ1Kf!#8N$3@!x4%!#j891D2S3Ag01EPS3B!tR&OfNO3fGO4fFO4!tN+EmS3CQ3>Q3?fP!tJ%3@fJ!t,%JfYfXfMfK!t[+!#B~%9S3D!tL=FJS3E!t8'S3Fn010!s#$20000!s40!v#,GhS3GfYfKfQO3S3HQ3FQ18Q1?!sE%IGS3IfXfQ!wI&Ig01JfS3JfHfI!v~%JfZfYfNfLfK!yl'!#Ci$9!sB9Q1~Q1C!u/$?Q1?!sm$4!#GJ$~Q1Eg01LDS3K!s>$2fGO3O9!u@1Q3Fi2Y1xi2Z2rbn10112Y00021112Z!u`3!s4-101!#jb:EfDO4fCO4!#Nu%!#IF&[!#bX&!#O1-\f[!#g>$Fp-0fF!#ij:M!#ij?g01MdS3LQ1df^f_fQ!#N=-^fUO2fT!$$@$kfS!s:%R!#O1$!sM/OO2fNO2O1fM!#Ow1M!#Ow8^!#OwE!tc%[f\fN!t</[fRO2fQ!tc'P!s:%O!tc039!#kr$S3M!#ku$!#PC'\Q!s9%!#PC<1!#5/%12Ji2[3Hs!#w\$[f1!~6,IfOO2S3NQ34!~:1Q3=Q3>fOfI!~$+IQ1KfH!}o%OQ1YfOQ1KfN!s7%P!~$>Q3AQ3B!t:%fNfMO3!#M2$!}v'Q!}q&OfO!}q&PfI!}q'XfWfLfJ!tL+!#NK%9!t:<E!t''S3Q!}i@!zy:DfCO4fBO4S3RO3g01O:fZfKfQ!#QP$GQ1AQ1ffZfKO2!s/%Q!ww$!vO%Q!s=$!vO%!}Z'O2Q1YfQQ1KfP!vL%S!uT$33Q!#6x+!sd$RfL!sd+LQ1KfK!sd'RQ1KfQ!sd%TO2!#7I3!se$TfN!se+N!|A+S3UQ1YfTQ1KfS!s7%V!sh+!#7u0!x-@O!|S%fSO3fLO4fKO4S3W!x11PfU!tP+UQ1KfT!t?%X!{>%S3YQ1Jf^f]fRfP!yW+fMfLfK!xB@!t?&!x?WJfIO4fHO4S3Z!#4=1`O1fJ!#4=2af`fL!#4='K!#4=:R!#4=?!~S&cfdfV!~S/cfZO2fYO2S3[!~V%X!s=%W!#4;2cfTO2fSO2S3\O1S3]fRO4S3^!#4D/R!#4D8c!#4DK`fafS!tE/`fWO2fV!#4D&U!s:%T!tl3`fQO2fP!#4J$_fOO4S3`!#4M,aQ!s<%!#4MI\4Hhit!s4$\!#4N+!{;$S!#@>$!yi$MQ!#TT&Q1YfS!wM+S3a!yu%b!#4w-!{4@N!v}%fRO3fKO4!#6\$!yW9!#Xf%O4S3cO!$$G'!sL'oQ3WQ3Zf0!$&v0K!#<q$!$&v'q!t]APfVO2fUfTO3fMO4!z?%!t]9KfJO4!{:$1!$&1'MfJO3S3d!$&4,r!t?AQ!xV%fUO3S3efNO4!#;9$!tB9L!vB'f2!$%J'3efL!w2&F!s{&RfXO2fWfV!u<$!#\#$!sB'SfYO2fXfWO3!s{$!u-$QfNO3S3f!vX/!s:&g!}`0fO1fPO3S3h!}c1gff!{~%i!$%iBX!}fGifjf\O3S3j!{Q,if`O2f_O2S3k!{{%^!s=%]!{{3i!~;'O1S3lfX!#?%1X!}c9i!}c5S3m!to:ffgfY!tB/ff]O2f\!}f'[!s:%Z!sl%n!sP1!~8+S3ofUO4S3p!}i-gQ!s<%O3S3q!}lC!#M>,!$&h,P!xd+DfQ!z&$!x45!$&h%3i!#L1+3BfVf\O2S3rO!#Nw'YQ3rQ1KfU!w~'[!w~-3p!vx0U!vx+Q3rO1Q3n!vl/!u%/!$'s2!u$,!z<'!{c,!y{0!$'s2gO1fTO!#911hfgfS!sO&!uP'Wf]O2S3s!uP0sQ1KfV!uP'\!zP>gfhfZO3S3t!x8,gf^O2!z=$!xb$\!s:%[!xb%u!xb/g!}G%!xb%vfVO4S3w!vY0V!vY-sO1Q3u!vY6!$,46ffefQO4S3xg01PVQ3>f\fVO2S3y!#7T%V!x,+S3zQ1Yf\!x5+O2S3{f8!v^&!#8<$y!#7b'33Q3{!s4$!vS&!s9%>f]fW!#Wa%!s:+Q1YfW!vl+S3|Q1Yf]!vt+S3}!sX+!x+-hO1fU!x+3ifhfTO4S3~!x/0Xf^O2S40!x//40Q1KfW!x/']!x/>hfif[O3S41!w],hf_O2S42f^!x2']!s=%\!v9$4!#z-/hfYO2S44fX!x5$45fWO4S46!x50W!x5,40O1Q43!x53f0!vf,_fY!vf7ZQ1KfY!vU$47Q1Yf`Q1Kf_!ww%!sU&!#Z='!sr'1f0!sC+Vf2f1!|{'S48Q1V!sF%S49!sX,!sJ$!sX$S4:!sR%Q4:Q1Vf3f!}a+g01Q9!sc%!$=T%!#Cq$!#4D$000i2]1m!zT$]!$1,$S4;!tm&4!#tz$]!#u$$S4<f0fbf\f2!tr%bf\O2Q4;Q4<f0Q1Yf^!x2+S4=Q1YfdQ1Kfc!s7%>f!wT$VQ4=Q4>O2Q!$5`-oO1f\!y^3pfof[O4S4?!y^0_feO2S4@O2S4A!ya-@Q1Kf^!ya'd!tD%B!yd:ofpfbO3S4C!y7,offO2S4D!t-%E!yg%d!s@%c!yg%!#{>/of`O2S4Gf_!yg%Hf^!#:H1^!yd-@O1S4IQ4F!yg'S4JO2S4KO2S4LO2fUQ1{Q4?Q4Lf9!s1$AQ4KQ2Cf^O!#pj,!uW$S4MQ2Cfe!s?/e!s?%NQ2DQ2FQ2HQ!#oP+!#l|$Q!#lx%!#l?/!uM$Of1!#lB,4PQ!#l8%!#g/XzQ2nQ2q!#g/3!#fpCg01QYS4QQ!#fu,4R!#j<&8Q32Q35!#d~$!#dr$!#di$!#da$!#dY$!zx'9!yF,1!uZ%S!#rf/!#bp%f0fjfdf7O!#ah$T!#an&^!#a~$4!s6$^!#au$!#am$!w`$BQ4J!w`'!wQ,!wB9!wH?`f1!wM&3O2S4TO4S4U!wCa!#jR'{O3!#jc,zQ2rO3!wYQ!s`$4R!sq,r!wQP!#h|$!#ht$!v'1!#hO%2!#KE$1!us%VO!#eK&4Sf3O2f4!ww7!#gi-f0Q1KfiO1!#3l%!x9$5O5!x9/!x/5g01R<S4W!uS$D!t^$!#3$7pfqfcO3S4X!~P,pfgO2S4Y!#3/$Z!#3$$e!s@%dO2S4[O2S4\O3S4]!s\%f0f`O2O1f_!~y2_!#>n,Bf`!sx%^O1S4_Q4\!#3&&i2_1z!va$_g00:lS4!$0a$A!vF$EQ1KQ4IO1S4aO2S4b!s<$D!#;[$!u2$d!sT/g01RZS4eQ1^Q!#6=$!tC$gQ4cO3g00<QS4h!wj'G!y,%1Af!#Ct$Y!s9-!#vI$S7!s9%f1f0O3O1i2`1y!sR$`!sX&4bQ4gg01SUS4i!xq1!s%%Y!t-0!s19Y!sS'|!tE%T;!tP+T^!yV%0O2O4!$${%!#:c%Q4E!v>$|!xU$EO2Q4aQ4fg01UBS4jQ1B!tU-K!s%$!tM9B!sj&1Kf0O1!t3&YQ4IQ4fQ4j!sA$!sr+j!sa0K!tJ$eQ1^f0!s_'S4kg01UgS4lQ4@Q4@!tq'@O2O<O<OBQ4cQ4c!s='cO2O<!#3q6g01VTS4m!#5;%a!zX%nO2g01W6S4oQ1\!$&6%4n!#B3%!t\&!s7$S4pQ4n!#DH'VQ4nQ1^!sO,pQ1^!#X@%!s[%3BfbfhO2S4qO2S4rQ1A!#5E-p-0Q!xJ0!$$]1SQ2[O3S4s!$$/%!sE2!$%l%g01WP!s-%X9!s-&Z!#zQ%Q2SO3!$$w$4t!$$w'!sn'4t!$%03O!$%2'Q!#6TCg01Y8S4u!#5f8!$$%91Y\S4v!sB7f6O6S4w!#6_A{g01Z@S4xQ!#;:%r!#;:%y!#~P'!#|,W4yQ2nQ2m!#8='!tTAQ4x!sS,!tC%!#~F^z!#8z/!#9bH30!tS$s!#9W'!#9YTi2a4__p!#|/$a!zM3!{v$f!#hF%f2Q3Bf3f1O2S4z!{j/z!{j-f2!{i,1Vf2f4O2S4{!#6P+36f4!#:a$2f5O2O3!#{>Kaf0!}R&3BffflO2O2fff3flQ1ffvfmO2S4|f4f9O7!#:l,^i2b!#@#$!v6%bi2c2z!#@I$ci2d2H!s2%d!#;6-O4Q4dQ1s!u'&4ZQ1KQ4_!#GN$!#;C:qfrfdO3S4}!#;C+qfhO2fg!#N$&f!s:%e!#G?$~O3S50Q1ef0O1f`!#;31`!#G-,nO1Q4~!#;#&!wt$_g01ZgQ4XQ4ZfeQ4[Q4_f_Q2Cf_!#F`-!u&$S51Q2Cff!s?/f!s?%2!#4>9!#BZ1!#F]E!}&:~Q!~L:4O6!{P/~!z|NaS53!tz-!$'6/!uL$4O2f!$'&&!#;6%2O2S55!#AU;aS56f0!#B'%!x&%uflO2S57fkO2S58Q1Kfj!#6R$AO2fkQ57fSO4!z%-!#Ao5!wV'!wG,!w8<!#Fo:4Of1Q4TO4!wHZ!wE:5O6Q31!wH-31!#3FSaS59!u81\f3!vb&54!w9%:!$/V/Q55f3O2S5;!$>c2!~U5aS5<!wY&^Q58!#QY$jO1!wA'!#F2AQ4`g01\QS5=g01\k!|-$O2S5>fe!#G]+!#=r$^O2S5?!|>-@!#P+'Q4h!#@;%5=Q1KQ1Vg01]BQ5>Q5@Q4i!sC$B!#AR-g01]d!#AW&KQ1Yg01^DQ4_Q5?!#A4C4kQ4lQ4^Q4^!#@]&^O2O<f_!tl&!#B9+!#Xj$Bfe!tz&!s@,!u/$!#A9$!z;4!#A4$4qO2Q!#@~/q!#@U+rQ4q!#8/-q!#@s/r!#@s5cfi!xR%!#@m2!#@p3!#@s4RQ4s!#@$%S5!sE+W!$B,6Q2b!{kC!#?tO!|&;7O6!#=FAqQ!#?g+w!#P5-!#?d<!t::8!t:I!#?Rmo!u+'z!#RL/rQ2{!#RL5!$?|\w!#S@P}!s[${!#@\,!#@^T!s+$S!#4J$i2e4__p!#Jb$e!zJ9!#@p$!#k[$Af0Q3Bf4f!#c@%Q1\f6!s@+!#@d,Q1Yf5!#T7&4!$=w'f5f6!sF%!$=7$!$=,R!#5J$!s+$e!#5M$3BfgfmO2S5B!}8%!}a%5BO2fgfmQ1Kfl!#Tw$fO1f3f4f8f:O:!#5m,!#5g$b!s+$c!s+$!#@u1O9Q1YQ4Yf`O2!$on$212AQ4GfDO6O4!s$%i2f2H!$>,$!$B8$Ai2g2H!$o}$g!s8%!w+$!$oM$g!#Pl$!#df'1012!#do%!sR$\!sL$@fNf0fLO!$n|$AfN!$q=,N!$qIJ!sJ$!$p+$!#g<'bg01^gS5CO!$2s1!$+T$UfT!$1_%VfN!x%%Jf]f\fQfO!$-7'fLfKfJ!$+C?!#z2%S5D!$:02cO3Q3YQ!$00/!tJ%@fV!tJ&zfPO!$/o4!sL%TfX!$#['XQ!#lY&!$8@$!$/^6JfbfafVfT!$#{'fQfPfO!u5@PO4fOO4S5E!u52!#|s9N!#~X&S5F!#o61dO1fNO3S5G!#hY0efdfPO4S5H!#{e%O!#{e:!#t;'!%6%$5I!#H0%!#s5;!#zb/g!#zb-S5J!}_'!#Hs7dfefWO3S5K!#Hs+df[O2fZ!#Hs&!s:&XO!#|P1d!$<w+S5LfSO4S5M!#zb,eQ!s<'N!$,PIh4Hdi!$:x$h!$,P+!xt%S!#su$>Q3|fQO2O2S5O!$,7/Jfaf`fUfS!$6^'fPfOfN!xe<fM!$5Q'5PO3g01_G!t/$afYO2S5Q!z2&YQ!$$@&S5RfSO2S5Sf1O3Q4o!tq&5Q!#qv-5S!#v,&!sG+!|m%Z!#rF347!}4%4!st&!#H<,e!$,[$O2S5TQ!$6{&!sB+\O2f[O2S5U!#Dx+UQ1KfZ!sM$5!$9M%!tM-Xf[!t8+!#p|%3|f]!#~A$V!s2$O2Q!#cY%2!#8[&!t_&f0!v1%V!v%+Q3k!tH+3kQ!#pD'5VO!$a%&_S5WQ2CfW!#M}-!}r$S5X!#\}-!#[G=!#N52!#iOa|!#VU8!#A[:!#VlA2n!#Vl+Q4w!#iJV!#=1$!um4V!#J6%!wJ&5;!#Nr$4!xD$5!#iJB!#<$$!#N|1mfdO2S5YfcO2S5ZQ1Kfb!yi'5Yf]O2S5[O2fcQ!#}E$f]Q5Yf5!#;I%!#<,$U!s+$!#Jz$!#Jt'4f=!sK&h!#9{,h!$ig$!#zo,[!z]+!$?>$!zH0}fW!zH+}!~H$!zH+!y[,!yL[!$bN,Q4Tf2!#tU+!$b7+^f4!#tl,5\!#PmE!#E'ErQ2wO3S5]!$],8!z6:!#a&C!t'%sQ!$`d%Q!$],'!zAp36f1!zA$f5!y`&4Vf4O2Q55O2!zBR5[Q!$0&'5Z!#:{$bO1fc!y}g!$#x,211000!s'$!sR%!#4t+3\Q!$Cp'3[!#4k+[!#5&,\!|o$VfUfTfSfR!#>v$fNfMf1!$pd%?fAfFfEfDfCOCQ1\Q!#=|$!#=j9!#=P'!#<e,tQ!$1s$Q!#=0;5K!#<$%Q!#<$>0!sb%!#?_,eO1fOO3S5^Q1\Q3x!ta&P!#?M:W!#?M1_!tX441Q!$-a%5`!$-a9!#?a/h!#?a0a!uW:1dfefffXO3S5bQ1eQ5TO1S5cfT!$Ru/fQ!s9%S5d!u}@!ud$hQ!$:#%!uj$QQ1]Q3mQ!$;CAf0!$8S0Q!#CQ$3~!sm&S!vY;Z!vY0!uW7kflf^!#Ae-k!#=K&O1fZ!#cb1Z!vm9k!$Iq;5!$Hn-i!wk&!vCD!#Eb+jfifUO4S5e!u`&T!u`;[!u`Dlfmf_!u`/l!$@U+S5ff[O4S5g!uf0[!uf9l!$LYFjQ!$Bm&!uw+!s9'!uw>!|70j!$>-$S5!$EW1kfjfVO4S5!y]'U!v4;\!v4A!#H&$mfnf`O3S5j!{J$!#~%%b!#<|$aO2S5kO2S5l!vZ/m!$>M&S5mO1S5nf\O4S5o!v]0\!v]9m!$ES55p!tk:jfkf]!tH/jfaO2!$#O$Q1kf_!s:%^O!#Il1j!#J;+S5qfY!wO0kQ!s9%O3S5r!}0D!w>+lfk!#3k$s!w>&W!w>;^!w>A4CQ!$5X?!vM0o!|l=g!uJ-mQ!{&%!ys@!$9=,mO1!$M-$!yp/nfmfYO4S5t!uX&X!uX;_!uXB]!$+x-!wx+!$+I=!uj0p!uj=o!uj-nQ!z7%!#Nv=S5uO2f5Q1{Q5tQ5uf1g01_cS5vQ5jQ5mQ5ZQ5lf\Q2Cf\!#Ix-!$CQ$5wQ2Cfc!s?/!$=:$5x!$4o/53Q!#nG3r!#FB$yfbO2S5zQ1Kfa!vK$2AO2fbQ5yfL!#nG/!#[=-!#nG,\O1Q!tV,!tG39Q!#k5-z!w[%aO1!t/'5!t/c!uP8iO2S5{fhO2S5|Q1Kfg!uP,hQ5{fP!uPD4WQ1BfbQ1B!t&0nfeO2!#I{$}Q!$,`&S5~!#n7%0129!v3S|!v3%gO1!tj'!v3Bg01aNS60Q19Q5lO2S61g01anS6!w~$kO2S63O6!u9/!#Ru1nf_O2f^O2S64Q!$H|'5}O2Q1VQ5~Q64O2!uFL!#Fp/!#JZC2^f2!$;q%6O2!#J\$a!#JGD!#Pl\5]!$&\HoQ1AQ5]!%&Q+!%&A&1O2S65!#JC3S66!#KJ'66!#g}Zi2i4__x!#bw$!$6Y6!#Qs%:Q!$}C&38Q5!we$!#R6/4f5O2S6!$}g+67f6!#K,N!#gQ$i!$<y$!zK'!}d0>!$%90!|C661Q63O6O:!#5e5Q5j!#5f'!zY$!#A71nfofaO3S68Q1eQ64O1S69f]O4!sP$Fp-0fZ!#8=:a!#8=5f3!#7q/a!#7q8r!#7q:f0!#7p,p!#;W%!#:\=i2j1!%Yb$jf1!#>f0!uH%5}!tE%c!}7%b!#>Q%!uZ%f0O6i2k5Hski!%,+$k!#jB$l3IH!$&y$li2m3IH!}K%m!#j+'1!#j+4012Ai2n3IH!$0Q$n!sS?!#k?$o2H!#l2$!u9%!#is$hQ!#_q%OQ!#in,!#f|<OO4fNO4Q5PO!$g:55EQ5F!$g:2O!$d_$!$g:EEfQO4fP!$eg<O!$f0&f1O6Q3f!$fwGEfRO4fQ!s|=P!uL'!$fe-EfPO!$fe'E!#L^$!$fV$E!$fG+UfR!sK&!ub&!s7$S6:Q1\Q!#GZ$5!$ey/5pQ!#CuA!#rU0!$bD,T!tR+DfUQ1DQ!t4%!#Hy/!$bD%5iQ1]O2S6;O!$a9;!su,!u1'Q!$a94kfj!$a93kO1fX!t6&s!t6$O!$^k05e!#Cl/j!#Cl%6;fPQ1{!tk%f0g00L8S6<!%d],Rf0fP!#r5'R!#r%,R!#r5Uhi2p1b!w2$p01!%'?$!$L5$!sQ$!#Xj$p!sW-\!sR43!sR&\!sR%i2q3He!|R%q!s_-[!|R&3NQ!#sB4GfXfJ!yb$3Q!%/:'Q3IfW!%1%$!sL%JfGfH!#r2$D!%118!%-o2Hf0O4!%K-$~Q1EQ3K!s9$2fF!%-j6Q!%-_BQ3RO3Q3H!u>$!#s/00!|h>!$yZ&6=!uR0ZfS!uR/JfK!%1\&\f[fPfN!$u&'!#[s$!%1\$!sB5!uk3K!uk$J!uk/K!uk$I!uk66=!ukD!~o:G!%&''6>O!#ta0]!%Z4&!#Kz-^f]fIO!$|&&H!#:`:O!#Kw63!#[u0O!#:a8`f!$zyJ]f^!#4h$!#Lj&]!$|@&!su%R!s:%Q!#Qd2]fNO2fMO2O1S6?!$w0$!#;b'^Q!s9%!#tLAS6@!~h$J!#p^$!#9??!$yS&6A!wL;FfEO4fDO4S6BO!#9c56=Q6>!#9c2H!%6#$!#9cG!$yG%!tN;H!%:d&!$yh,J!xk%!#9l,5DQ3c!#9/0IO!#9/,JO!#9/6NfKO!#9//!s7$S6C!z'0cO1!$q_$!z'/dfcfOO4S6D!$xJBU!z-8!$sJ:!z-0f!z-<3^!y--dQ!%'#$!#zTD!#:r23!$Fc$DfNQ1DQ!un6!#:i%6D!#:i%E!#:i<M!w'+!vk'!#:i5dfc!#:i3d!#cO+5H!#:i6!se,cfbfNO4!#:x/c!$}4$Q6EfIQ1{!tz%f0Q!#:s/Kf0fI!#:s'K!#:g,K!#:sP!|`'!#6e,YfR!#6e-IfJ!#6e&[fZfOfM!%5e'!%]>%9!sB9!#6e2Jf0!|%$!#6e,Jf0O2fH!#6e6A!#6e4Q6BO3g01c_S6F!s{%!w?$!&9}$?O1Q3If[fTO2!zK$?f0O2S6!#6V&VQ1Wf0O1fS!#L{%aQ1Z!#T4$O2O2i2r1r!v2$rQ6@f8!t'8]fVO2Q!sy5!#~D%3X!sy0!sf5^fW!tk+1!#6$$!sm'1O1f!$d,%3zQ1Z!|m%O!#mx0aO1!~A%!}q/bfa!%,E$!}n$L!}n;S!}n75M!}n0S!}n9d!#8vKafb!$}`$!#8O&a!${{+Q1kfV!s:%U!#8v2a!%B^+S6H!#H{$!~n+bQ!s9%!~nB!#8m%!w4,`fY!w4+3!w414O1!sC%VQ5RQ1Zf4!w4-!sH$5O1fZ!sH%47Q1Zf5!vU%\Q!#r=?!#q{'46Q!#q6;3LQ!#q-%U!v5%ZQ1ffefY!v5&!#q@%!#q,>!uh+!t{$7O1f\!yS&}Q1Zf8!t{%s!v,/ff_O2!s7+!~V1f0!~O,WfX!~O'ifhf]f[!$zk'fXfWfV!~O%!sB5!~O3X!~O$W!~O/X!~O$V!~O6!#<?<VO4fUO4!~n6!#<Q9TfSO4!#97$!~/$jf<!xt&9O2f5!#<C%!#Gr'JfUfVf9!uh%gfff[f!$:G+!#z'$!uh%!sB5!uh3Vf9!t{$!uh-V!tC$T!uhLfS!#Pg&O3g01d9fgf`f:f6O!$]O$>Q1Tf:O1f`!sF$e`fhfaf;f7O4g01gHS6IQ1?f;fh!sF$g_Q1!%qf&kO1fiO3Q1?Q!sK%0fjO3Q1Qfm!%#P+pB112YS6JO2g01h8!se,lO1!sV%!se,k!se%n!se3f0O3i2s5lemm!%jr$sg01hi!tW1fPO2Q6Jf0f=!sg%212Hi2t3Hf!#[c$tQ1Qfjf;O2Q!%u:6lfkf`f^!%,x'f[f1f0!$8~<XfWO4fVO4O3S6K!#6T+nO1f2O3S6LQ1Pfo!x=,]f@O4S6MO2S6N!#6p,qfpf3O!#=_-rfqf]O4S6O!u}%S6Pfcfbfaf`f_f5f4f\f[fZf3fXf2fVfLfN!$$o&O!#@40qO1f[O3S6Q!#840rfqf4!#84'\!#84:c!#84/S6R!#4'31dftfufgO3S6S!#7$+t!#hm&O1S6Tfc!#o61c!#8h8t!#8h-S6U!#5G9!$ay0bO2fa!t7%V!$a]$!#89'rQ!s9%S6W!$&XNr!%+i$S6X!vS1sfrf5!vS+]!vS;d!vS2Y!vS7ufvfhO3S6Z!uB,uffO2fe!uB%[fdO4S6\!vV0d!vV9u!vV1]!vV:1dfrfsfeO3S6^Q1eQ5zO1S6_fa!vT0sQ!s9%S6`!$#jD!vR'sO1!#yw$!vO/tfs!#ty$!vO$^!vO;e!#?26!#>J2vfwfiO3S6a!vO&4|fl!#>G&kQ1ffvfj!#>G2vfgO2ff!vp%bfe!zE2e!vm9v!#@/Ksftff!t?/sfjO2fi!tf'h!s:%g!tf3sfdO2fc!tf%cfb!wF0tQ!s9%O3i2u2w0i2v2v0!wO6u12v!$-x4tO1!$-%$!wP/vfuf8!wP+`!wP;g!wPA1dfxfy!#7N$!uA'xfiO2fhO2O1fg!v~2g!v~9x!v~<6\!u~-vQ!{k%!$//Mwfvf9!u]+a!u];h!u]Dyfzf!$'P/y!xG,S6dfhO4S6e!uc0h!uc9y!ycF6aQ!z\'!ut+w!s9&!$/+JwO1fa!xe3xfw!#6z$!v-$b!v-;i!}7Gzf{fmO3S6f!v4,zfqO2fp!{U'o!s:%n!{U3zfkO2S6g!}W$1S6hfiO4S6i!v^0i!v^9z!}CLwfx!#?8$!tE'wfnO2fm!tl'l!s:%k!tl3w!$t4+S6jff!wM0xQ!s9%!wM8!}71!w<+yfxf;!w<+d!w<;k!zDD|f}fo!ty/|fmO2S6k!#5P$S6lfk!}%2k!vd9|!#Qt$m!}+9e!ug-zQ!{E%!$/GJzO1fdO3S6n!z91{fzffO4S6o!u~&e!u~;l!z<G}f~fpO3S6p!v+,}ftO2fsO2S6q!ub%r!s=%qO2S6rO2S6s!v\/}!x~'S6tO1fl!vY2l!vY9}!vY%u!vY1S6v!v\'i!v\-{Q!{C%O3S6w!yH<S6x!$0<&6oQ6xf9f1O1!&6K+hO1Q1>!$%c,ff{!tT%yQ1Z!}e'!s>%Q1T!%^v$S6zQ1W!s2%O!#|k'zQ1Z!%_>'Q6yQ1W!sf%O!$&6&?f:fkf\O6!t>,6gQ1Z!#5|&!}x%Q1T!%i%$S6{Q1W!s2%!t5,{Q1Z!%iI'!sf$W!sf%!sK%!uO'L!uO26kQ1Z!$y-%1YQ6mQ1W!%iQ$!t%,mQ1Z!%s$&!sX%W!sX%!u8-0frfA!u8/!vP$lO2S6|!vP4f!y0$}!vK6}!vK1|!vK0!u<,MO!&;236uQ1W!%p@$!su,uQ1Z!s:%Q!&:Z/AfsfB!&:Z4|!{1%~!uz6~!uz,!$x~%5vQ6pQ6tQ6qQ6sflQ2C!$ie$!$6>&!|d$S70Q2Cfs!s?/s!s?%1!$/a-f@f8O!#bh,p+01Cp+01BfmO4S72!$4N6p+01DftO2S73!u1$74Q1Kfr!tu+fsQ73f]!$4Q&i2w5Hacc'!s5$w!s+$!$6%9lO1Q!u1,!tz872!$4-174O2!tN&!tG'!$4--!t>g!uz;zO2S75fyO2S76Q1Kfx!uz,yQ75fa!$7M/!tY=!$5@$r!$7S2~fuO2!w0%7Q!$7S'78!$7S1!vTX6!vT%xO1!ty'!vTI!$7]$6!xf$9Q62frQ6rO2S7:!$7X'r!$7X5~foO2fnO2S7;Q1Kfm!vH$7!$2M%78Q7;O2!uKU!$7a5!s%/!&?o:NQ2XO1S7<!vo%=!sG07<O2Q2UO3!%=p3!sL%!sU,Y!%>r,ZO3!sX-!$}<6!$9:-!%RU,8O2!$\d-f2!sD0:O2f6!sD,!$]C-!sL-9O2f5!sj-3!s>&7!&f1$!$::v!&>p0Q15O2S7>!$|&2!&=A'4!w0%?!$|:,!$^xH!$:k'v!sh%@!t10q!t1,!$;4-7A!%#a/!$~Vf!$</&7@!$~Kf7?!$~K9!$iF[7>!tfhA!$c&866!%#a$!%#eaii2x4__x!#sy$xi2y4__x!&k'$yi2z4__x!&k3$zi2{5__x1!#vR${Q!~HA!#3t&f0f7O2Q1Yf3f8!#<8+f3f9!s=%0f6!#=m&!s?$5f6O2S7Bf!&;p$f:!%$=&67!s9,5!$@:'1YQ7B!t1'8f9O2S7C!#=F'7C!sZ$7BO!#yO3!s+6!$@YC!s+$x!s+$y!s+$z!s+${f0Q1ZfTO1Q1W!s,%Zfq!s4%!s,$!#7|+!#;^/7fKfLfcfdO?!#88G79Q7:O6O:i2|4Hrb!%$t$|i2}3Ha!sQ%}!s+%!#G85Q6f!#G9'!$Ad6{f|fnO3S7D!#Hv%6|fkO2O1S7EfjO!$Ak,g!#J^:nO!#J^4!$Ak1n!#IQ7p+01@f!$AnF}Q!#N%$!#Ol<!z]%!$Ai3!uM,}fq!#Q?&p!#E]$o!tG%Q!u_%!%,6'k!#}/'!&tM$!$AYC!s+$!$ARC!sL$w!s+$}i2~4Hdj'!s4$~i303Hl!s3$30i314!#C&$0131i323!sN&3!#jT/6KQ6LQ6NQ6PQ1\Q!#h,$6O!#gv7!#g\53LQ!#gT0kO2!#Us$Q1kfi!s:%h!v>&!#gf%!#g5&S7F!sv450!#fh%Q6WO3S7G!#T[?!}B?31!s+$2Q3JfYfZf=!%,Y$!%-&+JfZf[f>O3!%,t1Jf\f]f@!s>&1!%,[2ofnfcfa!%q-'f^f]f\!#rh$!sB5!#rh2^fAO4f]O3S7H!#rk+^fAO2f\O3S7I!#rnJ[fZO4!$_{$!x#;7FQ!v_8!$/R/12Ji332Hk!vM$3f!$x+'Jf[f\f?O3S7J!%&p1nfmfbf`!%BK$^O1f]f\f[!#pp<ZfYO4fXO4S7KO3f4!sV$0fVg01iKfpf]f^fAfVf1Q!%I~AQ!#D;45!$U3'O3S7LQ!%#:jm!%Vi9!#?Y\{Q2r!#@z%z!s}hq!%>I/!%>~Iq!tO0S7M!#>BX!wP1VQ1^!&T@$VQ37f2O2Q4{!%x|$4O!%=yMS7N!$UE$dO1feQ1Z!$b%$WfcO1f4fUfV!$UH/!$yH6!yXO!yE-!#IC44T!#I<2!%#E35\!sI/O4!z0f7?!z0m7>Q7?!z0u!#Eo4!y[\!x]'!%Qe$1ZfF!x]%FO1f3f=!$[#1!x]6O8!#|n1\O4f0i341XpB0134!$:S%J!s4$!#82&7J!$V>/!#5#6!#7_%6M!%~z$!#7P&]f@O2f[O3O9Q7KO3g01k5!#8F67HQ7If[fZfYf0O=Q6F!#5m+!$$?,!$>B%Zg01l[S7OQ1Ef0!t=,_fBO2f]!#Q@$i353pre!u@$5O2!syB[Q!st4`fCO2f^!st%!sm%Q1\Q!#{d6^!#{d9!#{J53LQ!#{B$58!#>4$jQ1ffu!%RI$O3!#rZ%Q!#zk;3LQ!#zc%|!sf%gQ1ffrff!sf'!#zu$!#zb>!#l$'!u}5]!u}5bfEO2f`!u}%f!#v[2!up$!$B|+_!s{,!#qC/0!#Ca%4f0!t0&2!t0,dfGO2fbO3O3S7P!$H`$!#u1-Q7PO4Q1:Q1;!x15!t_/3f2!t+&!%u_$4!sE14f3f2O4!s821O!#6r'S7Q!sw4!&RB$!s800O4O2!sl1!uK'!&gZ%7R!sw%Q7R!sw1!&}|$4!s822!tQ,g01m8!tF%f0O4!&2G9362l2!zQ$6i372l1!s2$7i381E!s1$8i394bas!{e%9!v[:7QpB1136!s+$7!s+$8!s+$9f0fyfxf4!wk,ffIO2fdO3S7Sf1O5!uN1!sS$!uN0yfxQ7S!vH%!sP/zfy!$+{$!s8/!t5,gfJO2fe!x''!#pl$!#pZ06vQ!#mz7!$|E9|f{f7!t?0}f|!t?,jfMO2fh!#X~$3!&aU$naS7T!sT'~f}O3Q3KfkfNO2S7Ufif0O5Q!sH0Q7UO4!'8V%!#F>,lfOO4S7V!#~y$!tA'lfOO2fjO3S7Wf>g020?!#s[%~O1Q7Vfkf0fdO6!u=/!#Nr$~Q7WO4Q25Q1E!tO,p+01A!sG$!tw%mfPO2fkf0O5!#7|+212}i3:4Hsc!yP%:i3;2_H!s2$;!%Sc<i3<4HscCpB213<!sn$A!s2,3<i3=4H!#6f&=!#5}$!st7!$>s$!sf$?!#9Z-!x7$!$`#-5!$9z$3!%pO$pi3>3Hgo!s9$>!s9$|i3?4Hrbs!s:$!#Tz$Ji3@4Hb!'Fy$3@i3A4Hb!'Fz$3A!%V8>!#PW't!sLCi3B3rb!s3$3B!uX?012J!uL21!$OU%!$bq-[!up4@!$<l%[!sR%!|F$!#ye&V!'F,&!|Z/WfVfB!#9q'A!#V#:H!#V#5!#W40YfZ!z]$@Q22!%=C&O4fLO!&BU/Y!'M]+!'MZ$!#Vh,H!#y;8Y!$$TE1dfVfW!tN,M!%Xv%4fI!tN1VfGO2fF!#Xt$X!'Oj$!#WQ'WQ!s9%!$:OAei3C4Hacc!yS$Ci3D4Hhl'!s4$Di3E3Hh!wq$3Ei3F4Hef!sA%Fi3G3He!sA%G!x-$B!s+$C!s+$D!s+$E!s+$F!s+$!sJ%!'O@$!'MQ%!xj-!'MKSi3H2I!}b%Hi3I4rest!s4$!t&%!$H0$2i3J2k!#W\$Ji3K2s!s2%K!#9F+i3L3e_si3M3e_ki3N3e_wi3O3e_!'dj$;01014113L13M13N13Oi3P1a!so$P!#3Y&2<i3Q2!'P5$3Qi3R2!$E7$3R!s+$!u7$39o").
Qed.


Lemma v_addi_zw : forall a i, v_addi (zw a) i = zw (a + i).
Proof.
  intros a i. unfold v_addi. rewrite u_zw. apply zw_eqm.
  rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma lit4_zw : forall E p, zw (ed E (lit4 p)) = v_addi (zw (ed E p)) 4.
Proof. intros E p. unfold lit4. rewrite mkAdd_ed, v_addi_zw. reflexivity. Qed.

Lemma lin_addr : forall E g imm s k x,
  lin (mkAdd g (ELit imm)) = (s, k) -> x = zw (ed E g) ->
  zw (ed E s + k) = v_addi x imm.
Proof.
  intros E g imm s k x Hl ->. rewrite v_addi_zw.
  pose proof (lin_ed E (mkAdd g (ELit imm))) as H. rewrite Hl in H. cbn [fst snd] in H.
  rewrite <- H, mkAdd_ed. reflexivity.
Qed.

Lemma zw_land_m2 : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 ->
  zw (Z.land a (-2)) = zw (Z.land b (-2)).
Proof.
  intros a b H. apply zw_eqm. rewrite !land_mod by lia. rewrite H. reflexivity.
Qed.

Lemma v_jalr_zw : forall a i, v_jalr (zw a) i = zw (Z.land (a + i) (-2)).
Proof.
  intros a i. unfold v_jalr, jalr_tgtZ. rewrite u_zw. fold (zw (Z.land (a mod 2 ^ 64 + i) (-2))).
  apply zw_land_m2. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Definition load_res_ok (sz : msize) (sgn : bool) : Prop :=
  match sz, sgn with SZ8, false => False | _, _ => True end.

Lemma load_cases : forall C E regs pc mem rom w sz sgn rd rs (imm : bv 12) bs V vbx raw,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load sz sgn rd rs imm, 4) ->
  load_res_ok sz sgn ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) (msize_bytes sz) = Some bs ->
  bytes_le_to_Z bs = V ->
  ed E raw = V -> vars_ok E vbx -> funs_ok E (c_fb C) ->
  exists v', RiscvSemantics.step segs (mkst regs pc mem rom)
             = MachineOk (mkst (if bv_eqb rd 0%bv then regs else regupd regs rd v') (v_addi pc 4) mem rom)
        /\ zw (ed E (load_result C vbx sz sgn raw)) = v'.
Proof.
  intros C E regs pc mem rom w sz sgn rd rs imm bs V vbx raw Hf He Hd Hok Hrd Hbs Hraw Hvb Hfb.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen.
  pose proof (bytes_le_to_Z_bound bs) as HbV. pose proof (bytes_le_to_Z_nonneg bs) as HbV0.
  rewrite Hlen, Hbs in HbV. rewrite Hbs in HbV0.
  assert (HuV : bv_unsigned (zw V) = V).
  { apply u_zw_small. destruct sz; cbn [msize_bytes Z.of_nat] in HbV; lia. }
  unfold load_result.
  destruct sz; destruct sgn; cbn [msize_bytes] in *; try (exfalso; exact Hok).
  - destruct bs as [|b [|]]; cbn in Hlen; try discriminate.
    rewrite bytes_le_to_Z_1 in Hbs.
    eexists. split; [exact (step_lb segs regs pc mem rom w rd rs imm b Hf He Hd Hrd)|].
    rewrite (mkSx_ed vbx (c_fb C) E Hvb Hfb), Hraw. unfold v_lb.
    change (Z_to_bv 64 (bv_signed b)) with (zw (bv_signed b)). f_equal.
    unfold bv_signed. rewrite Hbs, szwrap8. reflexivity.
  - destruct bs as [|b [|]]; cbn in Hlen; try discriminate.
    rewrite bytes_le_to_Z_1 in Hbs.
    eexists. split; [exact (step_lbu segs regs pc mem rom w rd rs imm b Hf He Hd Hrd)|].
    rewrite Hraw, <- Hbs. reflexivity.
  - eexists. split; [exact (step_lh segs regs pc mem rom w rd rs imm bs (zw V) Hf He Hd Hrd
                                        ltac:(rewrite HuV; exact Hbs))|].
    rewrite (mkSx_ed vbx (c_fb C) E Hvb Hfb), Hraw. unfold v_lh. rewrite HuV, szwrap16. reflexivity.
  - eexists. split; [exact (step_lhu segs regs pc mem rom w rd rs imm bs (zw V) Hf He Hd Hrd
                                        ltac:(rewrite HuV; exact Hbs))|].
    rewrite Hraw. reflexivity.
  - eexists. split; [exact (SymExec.step_lw segs regs pc mem rom w rd rs imm bs (zw V) Hf He Hd Hrd
                                        ltac:(rewrite HuV; exact Hbs))|].
    rewrite (mkSx_ed vbx (c_fb C) E Hvb Hfb), Hraw. unfold v_lw. rewrite HuV, szwrap32. reflexivity.
  - eexists. split; [exact (step_lwu segs regs pc mem rom w rd rs imm bs (zw V) Hf He Hd Hrd
                                        ltac:(rewrite HuV; exact Hbs))|].
    rewrite Hraw. reflexivity.
  - eexists. split; [exact (step_ld segs regs pc mem rom w rd rs imm bs (zw V) Hf He Hd Hrd
                                        ltac:(rewrite HuV; exact Hbs))|].
    rewrite Hraw. reflexivity.
Qed.


Lemma zbits_eq : forall sz, zbits sz = 8 * Z.of_nat (msize_bytes sz).
Proof. intros []; reflexivity. Qed.

Lemma step_sound : forall C E base rom ss ms i ss' scs rds rds' w,
  fetch_word segs (zw (ed E (s_pc ss))) = Some w ->
  is_ecall w = false ->
  decode_any w = Some (i, 4) ->
  step C i ss rds = Some (ss', scs, rds') ->
  scs_denot segs base E scs ->
  funs_ok E (c_fb C) ->
  st_ok segs E base rom ss ms ->
  exists ms', RiscvSemantics.step segs ms = MachineOk ms' /\ st_ok segs E base rom ss' ms'.
Proof.
  intros C E base rom ss ms i ss' scs rds rds' w Hf He Hd Hs Hsc Hfb
    (regs & -> & Hregs & Hinv).
  destruct Hinv as (Hvb & Hfl & Hdj & Hsok & Hef & Hhl & Hrdc).
  set (mem := mem_denot E base (s_log ss)) in *.
  set (pc := zw (ed E (s_pc ss))) in *.
  assert (REG : forall rd e v,
    zw (ed E e) = v ->
    st_ok segs E base rom (sset ss rd e (lit4 (s_pc ss)))
          (mkst (if bv_eqb rd 0%bv then regs else regupd regs rd v) (v_addi pc 4) mem rom)).
  { intros rd e v Hv. exists (if bv_eqb rd 0%bv then regs else regupd regs rd v).
    split; [unfold sset; cbn [s_pc s_log]; rewrite lit4_zw; reflexivity|].
    split; [apply regs_ok_upd; [exact Hregs | exact Hv]|].
    unfold inv_ok, sset; cbn [s_vb s_flat s_dj s_sok s_log s_rd].
    split; [exact Hvb|]. split; [exact Hfl|]. split; [exact Hdj|]. split; [exact Hsok|].
    split; [exact Hef|]. split; [exact Hhl | exact Hrdc]. }
  destruct i; cbn [step] in Hs; try discriminate.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_lui segs regs pc mem rom w rd imm Hf He Hd)|].
    apply REG. reflexivity.
  - destruct (s_pc ss) as [pz| | | | | | | | | | | | | | | | | | ] eqn:Hpc in Hs; try discriminate.
    injection Hs as <- <- <-.
    eexists. split; [exact (step_auipc segs regs pc mem rom w rd imm Hf He Hd)|].
    rewrite <- Hpc. apply REG. cbn [ed]. unfold v_auipc, pc. rewrite Hpc. cbn [ed].
    rewrite u_zw. apply zw_eqm. rewrite Zplus_mod_idemp_r. reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_jal_link segs regs pc mem rom w rd imm Hf He Hd)|].
    exists (if bv_eqb rd 0%bv then regs else regupd regs rd (v_addi pc 4)).
    split.
    + unfold sset; cbn [s_pc s_log]. unfold btgt. rewrite mkAdd_ed. cbn [ed].
      unfold pc. rewrite !v_addi_zw. reflexivity.
    + split; [apply regs_ok_upd; [exact Hregs | apply lit4_zw]|].
      unfold inv_ok, sset; cbn [s_vb s_flat s_dj s_sok s_log s_rd].
      split; [exact Hvb|]. split; [exact Hfl|]. split; [exact Hdj|]. split; [exact Hsok|].
      split; [exact Hef|]. split; [exact Hhl | exact Hrdc].
  -
    assert (Htgt : v_jalr (getr regs rs1) (bv_signed imm)
                   = zw (Z.land (ed E (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm)))) (-2))).
    { rewrite (Hregs rs1), v_jalr_zw, mkAdd_ed. reflexivity. }
    assert (GO : forall (tgt : expr) scs0,
      Some (sset ss rd (lit4 (s_pc ss)) tgt, scs0, rds) = Some (ss', scs, rds') ->
      zw (ed E tgt) = v_jalr (getr regs rs1) (bv_signed imm) ->
      exists ms', RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk ms' /\ st_ok segs E base rom ss' ms').
    { intros tgt scs0 HS Ht. injection HS as <- <- <-.
      eexists. split; [exact (step_jalr segs regs pc mem rom w rd rs1 imm Hf He Hd)|].
      exists (if bv_eqb rd 0%bv then regs else regupd regs rd (v_addi pc 4)).
      split; [unfold sset; cbn [s_pc s_log]; rewrite Ht; reflexivity|].
      split; [apply regs_ok_upd; [exact Hregs | apply lit4_zw]|].
      unfold inv_ok, sset; cbn [s_vb s_flat s_dj s_sok s_log s_rd].
      split; [exact Hvb|]. split; [exact Hfl|]. split; [exact Hdj|]. split; [exact Hsok|].
      split; [exact Hef|]. split; [exact Hhl | exact Hrdc]. }
    destruct (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm))) eqn:Ht;
      try (destruct (existsb _ (c_rets C));
           [ pose proof Hs as Hs2; injection Hs2 as _ Escs _; rewrite <- Escs in Hsc;
             eapply GO; [exact Hs|]; rewrite Htgt;
             pose proof (Forall_inv Hsc) as HJ; cbn [sc_denot] in HJ; exact (eq_sym HJ)
           | eapply GO; [exact Hs|]; rewrite Htgt, (mkAnd_ed (s_vb ss) (c_fb C) E Hvb Hfb); reflexivity ]).
    eapply GO; [exact Hs|]. rewrite Htgt. reflexivity.
  -
    destruct (match sz, signed with SZ8, false => true | _, _ => false end) eqn:Hgd; [discriminate|].
    assert (Hok : load_res_ok sz signed) by (destruct sz, signed; cbn; try exact I; discriminate).
    destruct (lin (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm)))) as [s k] eqn:Hlin.
    destruct (note_flat (s_flat ss) s k (Z.of_nat (msize_bytes sz))) as [[fl1 ra] scf] eqn:Hnf.
    pose proof (lin_addr E _ _ _ _ _ Hlin (Hregs rs1)) as Haddr.
    destruct (lookup (c_ma C) fl1 (s_log ss) s k (Z.of_nat (msize_bytes sz)) ra (s_dj ss) [])
      as [[res dj1] scd] eqn:Hlk.
    assert (Hscf : scs_denot segs base E scf).
    { destruct res; [discriminate| |]; [injection Hs as _ <- _ | ];
      [ apply scs_denot_app in Hsc as [H _]; exact H |].
      destruct (rd_known (s_rd ss) s k (msize_bytes sz));
        [injection Hs as _ <- _; apply scs_denot_app in Hsc as [H _]; exact H|].
      destruct (pick_read (c_av C) s k (msize_bytes sz) (s_next ss) rds) as [[rv0 fr0] rds0];
        cbv beta iota zeta in Hs; injection Hs as _ <- _;
        apply scs_denot_app in Hsc as [H _]; exact H. }
    destruct (note_flat_sound base E (s_flat ss) s k _ fl1 ra scf Hnf ltac:(lia) Hfl Hscf)
      as (Hfl1 & Hfra & Hras & Hralo & Hrahi & Hraf & Hcov).
    assert (Hhl1 : log_hulled fl1 (s_log ss)).
    { unfold log_hulled in *. rewrite Forall_forall in Hhl |- *. intros e Hin. apply Hcov. exact (Hhl e Hin). }
    assert (FIN : forall bs vbx (raw : expr) dj1' scs0 rd1 nx rdsx,
      rdn segs mem (v_addi (getr regs rs1) (bv_signed imm)) (msize_bytes sz) = Some bs ->
      ed E raw = bytes_le_to_Z bs -> vars_ok E vbx -> Forall (dj_ok E) dj1' -> Forall (rd_ok segs base E) rd1 ->
      Some (SS (lit4 (s_pc ss))
               (if bv_eqb rd 0%bv then s_regs ss else sr_upd (s_regs ss) (ridx rd) (load_result C vbx sz signed raw))
               (s_log ss) nx vbx fl1 dj1' (s_sok ss) rd1, scs0, rdsx) = Some (ss', scs, rds') ->
      exists ms', RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk ms' /\ st_ok segs E base rom ss' ms').
    { intros bs vbx raw dj1' scs0 rd1 nx rdsx Hrd Hraw Hvbx Hdj1 Hrd1 HS. injection HS as <- <- <-.
      destruct (load_cases C E regs pc mem rom w sz signed rd rs1 imm bs _ vbx raw
                  Hf He Hd Hok Hrd eq_refl Hraw Hvbx Hfb) as (v' & Hstep & Hv').
      eexists. split; [exact Hstep|].
      exists (if bv_eqb rd 0%bv then regs else regupd regs rd v').
      split; [cbn [s_pc s_log]; rewrite lit4_zw; reflexivity|].
      split; [cbn [s_regs]; apply regs_ok_upd; [exact Hregs | exact Hv']|].
      unfold inv_ok; cbn [s_vb s_flat s_dj s_sok s_log s_rd].
      split; [exact Hvbx|]. split; [exact Hfl1|]. split; [exact Hdj1|]. split; [exact Hsok|].
      split; [exact Hef|]. split; [exact Hhl1 | exact Hrd1]. }
    destruct res as [|delta wd v|]; [discriminate| |].
    +
      assert (Hscd : scs_denot segs base E scd).
      { pose proof Hs as Hs2. injection Hs2 as _ E2 _. rewrite <- E2 in Hsc.
        apply scs_denot_app in Hsc as [_ H]; exact H. }
      destruct (lookup_sound base E _ _ _ _ _ _ _ _ _ _ _ _ Hlk Hscd Hdj Hfl1 Hhl1 Hef Hras Hralo Hrahi Hraf)
        as (Hdj1 & _ & Hd0 & Hdn & Hrd).
      rewrite Haddr in Hrd.
      eapply (FIN _ (s_vb ss) _ dj1 _ (s_rd ss) (s_next ss) _ Hrd); [| exact Hvb | exact Hdj1 | exact Hrdc | exact Hs].
      rewrite (mkZx_ed _ _ E Hvb Hfb), (mkShr_ed _ _ E Hvb Hfb) by lia.
      rewrite subread_value by lia. rewrite Z2Nat.id, zbits_eq by lia. reflexivity.
    +
      destruct (rd_known (s_rd ss) s k (msize_bytes sz)) as [rv|] eqn:Hkn.
      *
        assert (Hscd : scs_denot segs base E scd).
        { pose proof Hs as Hs2. injection Hs2 as _ E2 _. rewrite <- E2 in Hsc.
          apply scs_denot_app in Hsc as [_ H]; exact H. }
        destruct (lookup_sound base E _ _ _ _ _ _ _ _ _ _ _ _ Hlk Hscd Hdj Hfl1 Hhl1 Hef Hras Hralo Hrahi Hraf)
          as (Hdj1 & _ & Hrd).
        assert (Hc : rd_ok segs base E (s, k, msize_bytes sz, rv)).
        { clear -Hrdc Hkn. induction (s_rd ss) as [|[[[s' k'] n'] v'] rest IH]; cbn [rd_known] in Hkn; [discriminate|].
          inversion Hrdc as [|x l Hx Hrest]; subst.
          destruct (expr_eqb s s' && Z.eqb k k' && Nat.eqb (msize_bytes sz) n') eqn:Heq.
          - injection Hkn as <-. apply andb_prop in Heq as [Heq H3]. apply andb_prop in Heq as [H1 H2].
            apply expr_eqb_eq in H1. apply Z.eqb_eq in H2. apply Nat.eqb_eq in H3. subst. exact Hx.
          - apply IH; assumption. }
        destruct Hc as (bs & Hrdb & Hbs).
        rewrite Hrdb, Haddr in Hrd.
        pose proof (rdn_length _ _ _ _ _ Hrdb) as Hlen.
        pose proof (bytes_le_to_Z_bound bs) as HbV. rewrite Hlen, Hbs, <- zbits_eq in HbV.
        pose proof (bytes_le_to_Z_nonneg bs) as HbV0. rewrite Hbs in HbV0.
        eapply (FIN bs (s_vb ss) _ dj1 _ (s_rd ss) (s_next ss) _ Hrd); [| exact Hvb | exact Hdj1 | exact Hrdc | exact Hs].
        rewrite (mkZx_ed _ _ E Hvb Hfb), Hbs. apply Z.mod_small. lia.
      *
      destruct (pick_read (c_av C) s k (msize_bytes sz) (s_next ss) rds) as [[rv fresh] rds2] eqn:Hpick.
      cbv beta iota zeta in Hs.
      set (vb1 := if fresh then (s_next ss, 2 ^ zbits sz) :: s_vb ss else s_vb ss) in *.
      assert (Hshape : Some (SS (lit4 (s_pc ss))
                 (if bv_eqb rd 0%bv then s_regs ss
                  else sr_upd (s_regs ss) (ridx rd) (load_result C vb1 sz signed (mkZx vb1 (c_fb C) (zbits sz) rv)))
                 (s_log ss) (if fresh then S (s_next ss) else s_next ss) vb1 fl1 dj1 (s_sok ss) ((s, k, msize_bytes sz, rv) :: s_rd ss),
                 scf ++ SCRead s k (msize_bytes sz) rv :: scd, rds2) = Some (ss', scs, rds')
              /\ scs = scf ++ SCRead s k (msize_bytes sz) rv :: scd /\ rds' = rds2).
      { split; [exact Hs|]. injection Hs as _ <- <-. split; reflexivity. }
      destruct Hshape as (Hs' & Escs & ->). rewrite Escs in Hsc.
      apply scs_denot_app in Hsc as [_ Hsc2].
      pose proof (Forall_inv Hsc2) as Hread. pose proof (Forall_inv_tail Hsc2) as Hscd.
      cbn [sc_denot] in Hread. destruct Hread as (bs & Hrdb & Hbs).
      destruct (lookup_sound base E _ _ _ _ _ _ _ _ _ _ _ _ Hlk Hscd Hdj Hfl1 Hhl1 Hef Hras Hralo Hrahi Hraf)
        as (Hdj1 & _ & Hrd).
      rewrite Hrdb, Haddr in Hrd.
      pose proof (rdn_length _ _ _ _ _ Hrdb) as Hlen.
      pose proof (bytes_le_to_Z_bound bs) as HbV. rewrite Hlen, Hbs, <- zbits_eq in HbV.
      pose proof (bytes_le_to_Z_nonneg bs) as HbV0. rewrite Hbs in HbV0.
      assert (Hvb1 : vars_ok E vb1).
      { subst vb1. destruct fresh; [|exact Hvb].
        pose proof (pick_read_fresh _ _ _ _ _ _ _ _ Hpick) as Hrv. subst rv.
        intros n0 b0 Hb; cbn [blookup] in Hb;
          destruct (Nat.eqb (s_next ss) n0) eqn:Hn; [|exact (Hvb n0 b0 Hb)];
          apply Nat.eqb_eq in Hn; subst n0; injection Hb as <-;
          cbn [ed] in HbV, HbV0; lia. }
      eapply (FIN bs vb1 _ dj1 _ ((s, k, msize_bytes sz, rv) :: s_rd ss) (if fresh then S (s_next ss) else s_next ss) _ Hrd);
        [| exact Hvb1 | exact Hdj1 | | rewrite <- Escs in Hs'; exact Hs'].
      -- rewrite (mkZx_ed _ _ E Hvb1 Hfb), Hbs. apply Z.mod_small. lia.
      -- constructor; [|exact Hrdc]. unfold rd_ok. exists bs. split; [|exact Hbs].
         rewrite Haddr. rewrite <- Haddr. exact Hrdb.
  -
    destruct (lin (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm)))) as [s k] eqn:Hlin.
    destruct (note_flat (s_flat ss) s k (Z.of_nat (msize_bytes sz))) as [[fl1 ra] scf] eqn:Hnf.
    pose proof (lin_addr E _ _ _ _ _ Hlin (Hregs rs1)) as Haddr.
    set (n := msize_bytes sz) in *.
    set (sok1 := if sok_known (s_sok ss) s k (Z.of_nat n) then s_sok ss else RG s k (k + Z.of_nat n) :: s_sok ss) in *.
    set (scs1 := if sok_known (s_sok ss) s k (Z.of_nat n) then [] else [SCStoreOk (RG s k (k + Z.of_nat n))]) in *.
    assert (Hshape : ss' = SS (lit4 (s_pc ss)) (s_regs ss) (SE s k n (sr_get (s_regs ss) rs2) :: s_log ss)
                              (s_next ss) (s_vb ss) fl1 (s_dj ss) sok1 (s_rd ss)
                     /\ scs = scf ++ scs1 /\ rds' = rds).
    { unfold sok1, scs1. destruct (sok_known (s_sok ss) s k (Z.of_nat n)); injection Hs as <- <- <-;
        repeat split; reflexivity. }
    clear Hs. destruct Hshape as (-> & -> & ->).
    apply scs_denot_app in Hsc as [Hscf Hscs].
    destruct (note_flat_sound base E (s_flat ss) s k _ fl1 ra scf Hnf ltac:(lia) Hfl Hscf)
      as (Hfl1 & Hfra & Hras & Hralo & Hrahi & Hraf & Hcov).
    assert (Hn8 : (1 <= n <= 8)%nat) by (unfold n; destruct sz; cbn; lia).
    assert (Hflat : 0 <= ed E s + k /\ ed E s + k + Z.of_nat n <= 2 ^ 64).
    { unfold flat_ok in Hraf. rewrite Hras in Hraf. lia. }
    assert (Hsok1 : Forall (sok_ok segs base E) sok1
                    /\ RiscvSemantics.store_ok segs base (zw (ed E s + k)) n = true).
    { unfold sok1, scs1 in *. destruct (sok_known (s_sok ss) s k (Z.of_nat n)) eqn:Hkn.
      - split; [exact Hsok|].
        clear -Hsok Hkn Hflat Hn8. induction (s_sok ss) as [|r rest IH]; cbn [sok_known] in Hkn; [discriminate|].
        inversion Hsok as [|r' l Hr Hrest]; subst.
        apply orb_prop in Hkn as [Hin|Hkn]; [|apply IH; assumption].
        apply in_region_sound in Hin as (Hs' & Hlo & Hhi).
        destruct Hr as (Hrf & Hle & Hst). unfold flat_ok in Hrf. rewrite Hs' in Hrf, Hst.
        eapply (store_ok_sub segs base (zw (ed E s + r_lo r)) (zw (ed E s + k)) (Z.to_nat (r_hi r - r_lo r)) n);
          [ rewrite u_zw_small by lia; lia | exact Hst | rewrite !u_zw_small by lia; lia
          | rewrite !u_zw_small by lia; lia ].
      - pose proof (Forall_inv Hscs) as Hst. cbn [sc_denot] in Hst.
        split; [constructor; [exact Hst | exact Hsok]|].
        destruct Hst as (_ & _ & Hst). cbn [r_s r_lo r_hi] in Hst.
        replace (Z.to_nat (k + Z.of_nat n - k)) with n in Hst by lia. exact Hst. }
    destruct Hsok1 as [Hsok1 Hstore].
    assert (Hstore' : RiscvSemantics.store_ok segs mem (v_addi (getr regs rs1) (bv_signed imm)) n = true).
    { rewrite <- Haddr. eapply store_ok_mono; [apply mem_denot_grows | exact Hstore]. }
    assert (Hmem : wbytes mem (v_addi (getr regs rs1) (bv_signed imm)) (word_to_le_bytes n (getr regs rs2))
                   = mem_denot E base (SE s k n (sr_get (s_regs ss) rs2) :: s_log ss)).
    { cbn [mem_denot]. rewrite <- Haddr, (Hregs rs2), word_to_le_bytes_zw by lia. reflexivity. }
    assert (POST : st_ok segs E base rom
              (SS (lit4 (s_pc ss)) (s_regs ss) (SE s k n (sr_get (s_regs ss) rs2) :: s_log ss)
                  (s_next ss) (s_vb ss) fl1 (s_dj ss) sok1 (s_rd ss))
              (mkst regs (v_addi pc 4)
                 (wbytes mem (v_addi (getr regs rs1) (bv_signed imm)) (word_to_le_bytes n (getr regs rs2))) rom)).
    { exists regs. split; [cbn [s_pc s_log]; rewrite lit4_zw, Hmem; reflexivity|].
      split; [exact Hregs|].
      unfold inv_ok; cbn [s_vb s_flat s_dj s_sok s_log s_rd].
      split; [exact Hvb|]. split; [exact Hfl1|]. split; [exact Hdj|]. split; [exact Hsok1|].
      split; [|split].
      - constructor; [|exact Hef]. unfold entry_flat; cbn [e_s e_k e_w]. exact Hflat.
      - constructor; [|]. { cbn [e_s e_k e_w]. exists ra. split; [exact Hfra | lia]. }
        unfold log_hulled in Hhl. rewrite Forall_forall in Hhl |- *. intros e Hin. apply Hcov. exact (Hhl e Hin).
      - exact Hrdc. }
    unfold n in *.
    destruct sz.
    + eexists. split; [exact (step_sb segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hstore')| exact POST].
    + eexists. split; [exact (step_sh_val segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hstore')| exact POST].
    + eexists. split; [exact (step_sw_val segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hstore')| exact POST].
    + eexists. split; [exact (step_sd_val segs regs pc mem rom w rs1 rs2 imm Hf He Hd Hstore')| exact POST].
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_opimm_gen segs regs pc mem rom w op rd rs1 imm Hf He Hd)|].
    apply REG. rewrite (sem_alu_sound _ _ E Hvb Hfb), <- (Hregs rs1). reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_shiftimm_gen segs regs pc mem rom w op rd rs1 shamt Hf He Hd)|].
    apply REG. rewrite (sem_alu_sound _ _ E Hvb Hfb), <- (Hregs rs1). reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_op_gen segs regs pc mem rom w op rd rs1 rs2 Hf He Hd)|].
    apply REG. rewrite (sem_alu_sound _ _ E Hvb Hfb), <- (Hregs rs1), <- (Hregs rs2). reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_opimm32_gen segs regs pc mem rom w rd rs1 imm Hf He Hd)|].
    apply REG. rewrite (sext32_low32 imm), (Hregs rs1).
    exact (sem_aluw_sound (s_vb ss) (c_fb C) E Hvb Hfb ALU_ADD (sr_get (s_regs ss) rs1) (ELit (bv_signed imm))).
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_shiftimm32_gen segs regs pc mem rom w op rd rs1 shamt Hf He Hd)|].
    apply REG. rewrite (sem_aluw_sound _ _ E Hvb Hfb), <- (Hregs rs1). cbn [ed].
    rewrite (zext32_low32 shamt). reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_op32_gen segs regs pc mem rom w op rd rs1 rs2 Hf He Hd)|].
    apply REG. rewrite (sem_aluw_sound _ _ E Hvb Hfb), <- (Hregs rs1), <- (Hregs rs2). reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_mul_gen segs regs pc mem rom w op rd rs1 rs2 Hf He Hd)|].
    apply REG. rewrite (sem_md_sound _ _ E Hvb Hfb), <- (Hregs rs1), <- (Hregs rs2). reflexivity.
  - injection Hs as <- <- <-.
    eexists. split; [exact (step_mul32_gen segs regs pc mem rom w op rd rs1 rs2 Hf He Hd)|].
    apply REG. rewrite (sem_mdw_sound _ _ E Hvb Hfb), <- (Hregs rs1), <- (Hregs rs2). reflexivity.
Qed.


Lemma run_acc : forall C fuel first dirs rds ss acc,
  exists pre, snd (run segs C fuel first dirs rds ss acc) = pre ++ acc.
Proof.
  intros C fuel. induction fuel as [|f IH]; intros first dirs rds ss acc; [exists []; reflexivity|].
  cbn [run].
  destruct (s_pc ss) as [pz| | | | | | | | | | | | | | | | | | ]; try (exists []; reflexivity).
  destruct (negb first && existsb (Z.eqb pz) (c_stops C)); [exists []; reflexivity|].
  destruct (fetch_word segs (Z_to_bv 64 pz)) as [w|]; [|exists []; reflexivity].
  destruct (is_ecall w); [exists []; reflexivity|].
  destruct (decode_any w) as [[i sz]|]; [|exists []; reflexivity].
  destruct (Z.eqb sz 4); cbn [negb]; [|exists []; reflexivity].
  destruct i;
    try (match goal with
         | |- context [ step C ?ii ss rds ] =>
             destruct (step C ii ss rds) as [[[ss2 scs2] rds2]|];
               [ destruct (IH false dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
                 exists (pre ++ scs2); rewrite <- app_assoc; exact Hpre
               | exists []; reflexivity ]
         end).
  destruct dirs as [|t dirs']; [exists []; reflexivity|].
  match goal with
  | |- exists pre, snd (let '(a', b') := ?ab in _) = _ => destruct ab as [a' b']
  end.
  match goal with
  | |- exists pre, snd (run _ _ _ _ _ _ ?ss2 (?sc :: acc)) = _ =>
      destruct (IH false dirs' rds ss2 (sc :: acc)) as [pre Hpre];
      exists (pre ++ [sc]); rewrite <- app_assoc; exact Hpre
  end.
Qed.

Theorem run_sound : forall C fuel first dirs rds ss acc ss' scs E base rom ms,
  run segs C fuel first dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  funs_ok E (c_fb C) ->
  st_ok segs E base rom ss ms ->
  exists ms', msteps segs ms ms' /\ st_ok segs E base rom ss' ms'.
Proof.
  intros C fuel. induction fuel as [|f IH]; intros first dirs rds ss acc ss' scs E base rom ms Hex Hsc Hfb Hst.
  { cbn in Hex. injection Hex as <- <-. exists ms. split; [apply mst_refl|exact Hst]. }
  assert (Hstop : (ss, acc) = (ss', scs) -> exists ms', msteps segs ms ms' /\ st_ok segs E base rom ss' ms').
  { intro HX. injection HX as <- <-. exists ms. split; [apply mst_refl|exact Hst]. }
  cbn [run] in Hex.
  destruct (s_pc ss) as [pz| | | | | | | | | | | | | | | | | | ] eqn:Hpc; try exact (Hstop Hex).
  destruct (negb first && existsb (Z.eqb pz) (c_stops C)); [exact (Hstop Hex)|].
  destruct (fetch_word segs (Z_to_bv 64 pz)) as [w|] eqn:Hf; [|exact (Hstop Hex)].
  assert (Hf' : fetch_word segs (zw (ed E (s_pc ss))) = Some w) by (rewrite Hpc; exact Hf).
  destruct (is_ecall w) eqn:He; [exact (Hstop Hex)|].
  destruct (decode_any w) as [[i sz]|] eqn:Hd; [|exact (Hstop Hex)].
  destruct (Z.eqb sz 4) eqn:Hsz; cbn [negb] in Hex; [|exact (Hstop Hex)].
  apply Z.eqb_eq in Hsz. subst sz.
  destruct i;
    try (match type of Hex with
         | context [ step C ?ii ss rds ] =>
             destruct (step C ii ss rds) as [[[ss2 scs2] rds2]|] eqn:Hstep;
               [|exact (Hstop Hex)];
             destruct (run_acc C f false dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
             rewrite Hex in Hpre; cbn [snd] in Hpre; subst scs;
             assert (Hsc2 : scs_denot segs base E scs2)
               by (apply scs_denot_app in Hsc as [_ Hsc]; apply scs_denot_app in Hsc as [Hsc _]; exact Hsc);
             destruct (step_sound C E base rom ss ms ii ss2 scs2 rds rds2 w Hf' He Hd Hstep Hsc2 Hfb Hst)
               as (msA & HstepA & HstA);
             destruct (IH false dirs rds2 ss2 (scs2 ++ acc) ss' _ E base rom msA Hex Hsc Hfb HstA)
               as (msB & HmsB & HstB);
             exists msB; split; [| exact HstB];
             eapply mst_step; [ destruct Hst as (rr & -> & _); reflexivity | exact HstepA | exact HmsB ]
         end).
  destruct dirs as [|t dirs']; [exact (Hstop Hex)|].
  destruct Hst as (regs & -> & Hregs & Hinv).
  pose proof Hinv as (Hvb & _).
  set (a := sr_get (s_regs ss) rs1) in *. set (b := sr_get (s_regs ss) rs2) in *.
  set (ab' := match c with
              | BC_LT | BC_GE => (mkSx (s_vb ss) (c_fb C) 64 a, mkSx (s_vb ss) (c_fb C) 64 b)
              | _ => (mkZx (s_vb ss) (c_fb C) 64 a, mkZx (s_vb ss) (c_fb C) 64 b)
              end) in *.
  destruct ab' as [a' b'] eqn:Hab.
  set (ss2 := SS (ELit (if t then pz + bv_signed imm else pz + 4)) (s_regs ss) (s_log ss) (s_next ss)
                 (s_vb ss) (s_flat ss) (s_dj ss) (s_sok ss) (s_rd ss)) in *.
  destruct (run_acc C f false dirs' rds ss2 (SCBr t c a' b' :: acc)) as [pre Hpre].
  rewrite Hex in Hpre. cbn [snd] in Hpre. subst scs.
  assert (Hbr : sc_denot segs base E (SCBr t c a' b')).
  { apply scs_denot_app in Hsc as [_ Hsc]. exact (Forall_inv Hsc). }
  cbn [sc_denot] in Hbr.
  assert (Htk : branch_taken c (getr regs rs1) (getr regs rs2) = t).
  { rewrite (Hregs rs1), (Hregs rs2). fold a b.
    destruct c; subst ab'; injection Hab as <- <-; unfold br_ok in Hbr;
      rewrite ?(mkZx_ed _ _ E Hvb Hfb), ?(mkSx_ed _ _ E Hvb Hfb) in Hbr;
      cbn [branch_taken]; unfold bv_eqb, bv_ltu, bv_lts; rewrite ?u_zw, ?s_zw;
      destruct t;
      first [ apply Z.eqb_eq; exact Hbr
            | apply Z.eqb_neq; exact Hbr
            | apply Bool.negb_true_iff; apply Z.eqb_neq; exact Hbr
            | apply Bool.negb_false_iff; apply Z.eqb_eq; exact Hbr
            | apply Z.ltb_lt; exact Hbr
            | apply Z.ltb_ge; exact Hbr
            | apply Bool.negb_true_iff; apply Z.ltb_ge; exact Hbr
            | apply Bool.negb_false_iff; apply Z.ltb_lt; exact Hbr ]. }
  assert (HstA : st_ok segs E base rom ss2
                   (mkst regs (if t then btgt (zw (ed E (s_pc ss))) (bv_signed imm)
                               else v_addi (zw (ed E (s_pc ss))) 4)
                         (mem_denot E base (s_log ss)) rom)).
  { exists regs. split; [| split; [exact Hregs | exact Hinv]].
    subst ss2. cbn [s_pc s_log ed]. rewrite Hpc. cbn [ed]. unfold btgt.
    destruct t; rewrite v_addi_zw; reflexivity. }
  destruct (IH false dirs' rds _ _ ss' _ E base rom _ Hex Hsc Hfb HstA) as (msB & HmsB & HstB).
  exists msB. split; [| exact HstB].
  eapply mst_step; [ reflexivity | | exact HmsB ].
  destruct t.
  - exact (step_branch_tk_gen segs regs _ (mem_denot E base (s_log ss)) rom w c rs1 rs2 imm Hf' He Hd Htk).
  - exact (step_branch_ft_gen segs regs _ (mem_denot E base (s_log ss)) rom w c rs1 rs2 imm Hf' He Hd Htk).
Qed.

Theorem run_ex : forall C fuel first dirs rds ss acc ss' scs E base rom ms,
  run segs C fuel first dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  funs_ok E (c_fb C) ->
  st_ok segs E base rom ss ms ->
  exists R, regs_ok E (s_regs ss') R
         /\ inv_ok segs base E ss'
         /\ msteps segs ms (mkst R (zw (ed E (s_pc ss'))) (mem_denot E base (s_log ss')) rom).
Proof.
  intros C fuel first dirs rds ss acc ss' scs E base rom ms Hex Hsc Hfb Hst.
  destruct (run_sound C fuel first dirs rds ss acc ss' scs E base rom ms Hex Hsc Hfb Hst)
    as (ms' & Hms & (R & Heq & Hregs & Hinv)).
  exists R. split; [exact Hregs|]. split; [exact Hinv|]. rewrite <- Heq. exact Hms.
Qed.

End Sound.
End FXG.
