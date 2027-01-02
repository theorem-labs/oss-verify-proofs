(* Data reads through a moving pointer, over ExtMem's extent component: the computable parts.
   A bx is ExtMem's sx plus
   - data extents  XD lo hi d s : bytes [lo, hi) of memory are the input bytes  ed E d  from index  a - s;
   - word facts    XW k d s a n : atom k is the little-endian value of the n input bytes at index  a - s;
   - absence facts XN d s lo hi pat : no position a in [lo, hi) starts the byte pattern pat in  ed E d  (index a - s);
   - a floor: fresh atoms are >= the floor, so atoms below it (the loop's parameters) keep their values.
   A load at atom+o that falls in no ordinary region but inside a data extent loads from a temporary, non-writable
   window region whose one chunk is  CVal n (SOff k 0)  for a fresh atom k (the environment is extended at k with
   the input word there); the step records the word fact for k.
   Linear facts are also read off two-atom conditions (a+x <u b+y) and sum aliases (a+x)+(b+y) = e+z, when the
   facts show the terms do not wrap. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import
  YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import
  FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop.
Import ListNotations.
Open Scope Z_scope.

Record xdata := XD { xd_lo : lin; xd_hi : lin; xd_d : nat; xd_s : lin }.
Record xword := XW { xw_k : nat; xw_d : nat; xw_s : lin; xw_a : lin; xw_n : nat }.
Record xnt := XN { xn_d : nat; xn_s : lin; xn_lo : lin; xn_hi : lin; xn_pat : list Z }.
Record bx := BX { bx_e : sx; bx_d : list xdata; bx_w : list xword; bx_n : list xnt; bx_fl : nat }.
Definition bss (s : bx) : sstate := sx_ss (bx_e s).
Definition bxx (s : bx) : xst := sx_x (bx_e s).

(* ---------- linear facts from conditions and aliases ---------- *)
Definition nw (G : facts) (F : list (lin * lin)) (a : lin) : bool := lin_le G F ([], 0) a && lin_le G F a ([], M64m1).
Definition cond_lin (G : facts) (F : list (lin * lin)) (c : acond) : list (lin * lin) :=
match ac_a c, ac_b c with
| SOff a x, SOff b y =>
  if nw G F ([a], x) && nw G F ([b], y) then
    match ac_c c with
    | BC_LTU => [(([a], x + 1), ([b], y))]
    | BC_GEU => [(([b], y), ([a], x))]
    | BC_EQ => [(([a], x), ([b], y)); (([b], y), ([a], x))]
    | _ => []
    end
  else []
| _, _ => []
end.
Definition alias_lin (G : facts) (F : list (lin * lin)) (p : sv * sv) : list (lin * lin) :=
match p with
| (SAlu ALU_ADD (SOff a x) (SOff b y), SOff e z) =>
  if nw G F ([a; b], x + y) && nw G F ([e], z) then [(([a; b], x + y), ([e], z)); (([e], z), ([a; b], x + y))] else []
| _ => []
end.
Definition lf_all (G : facts) (F : list (lin * lin)) : list (lin * lin) :=
F ++ flat_map (cond_lin G F) (f_conds G) ++ flat_map (alias_lin G F) (f_alias G).

(* ---------- fresh atoms ---------- *)
Fixpoint sv_max (v : sv) : nat :=
match v with
| SLit _ | SData _ _ _ => O
| SOff n _ => S n
| SAlu _ a b | SAluw _ a b | SMd _ a b | SMdw _ a b | SF2 _ a b => Nat.max (sv_max a) (sv_max b)
| SExt _ _ a | SF1 _ a => sv_max a
| SF3 _ a b c => Nat.max (sv_max a) (Nat.max (sv_max b) (sv_max c))
end.
Definition lmax (l : list nat) : nat := fold_right (fun n m => Nat.max (S n) m) O l.
Definition nmax (l : list nat) : nat := fold_right Nat.max O l.
Definition lin_max (a : lin) : nat := lmax (fst a).
Definition cv_max (cv : cval) : nat := match cv with CVal _ v => sv_max v | _ => O end.
Definition reg_max (r : region) : nat :=
  Nat.max (match r_base r with Some n => S n | None => O end) (nmax (map (fun c => cv_max (c_val c)) (r_chunks r))).
Definition facts_max (G : facts) : nat :=
  Nat.max (lmax (map fst (f_atoms G)))
   (Nat.max (nmax (map (fun c => Nat.max (sv_max (ac_a c)) (sv_max (ac_b c))) (f_conds G)))
            (nmax (map (fun p => Nat.max (sv_max (fst p)) (sv_max (snd p))) (f_alias G)))).
Definition ss_max (ss : sstate) : nat :=
  nmax [nmax (map sv_max (ss_regs ss)); nmax (map sv_max (ss_fregs ss)); nmax (map reg_max (ss_mem ss));
        facts_max (ss_facts ss); match ss_resv ss with Some a => sv_max a | None => O end].
Definition x_max (X : xst) : nat :=
  Nat.max (nmax (map (fun x => nmax (lin_max (xr_lo x) :: lin_max (xr_hi x)
                                     :: map (fun c => Nat.max (lin_max (xc_lo c)) (lin_max (xc_hi c))) (xr_zs x))) (xs_rs X)))
          (nmax (map (fun p => Nat.max (lin_max (fst p)) (lin_max (snd p))) (xs_le X))).
Definition b_max (s : bx) : nat :=
  nmax [ss_max (bss s); x_max (bxx s);
        nmax (map (fun x => nmax [lin_max (xd_lo x); lin_max (xd_hi x); lin_max (xd_s x)]) (bx_d s));
        nmax (map (fun w => nmax [S (xw_k w); lin_max (xw_s w); lin_max (xw_a w)]) (bx_w s));
        nmax (map (fun x => nmax [lin_max (xn_lo x); lin_max (xn_hi x); lin_max (xn_s x)]) (bx_n s));
        bx_fl s].
Definition fresh (s : bx) : nat := b_max s.

Definition lin_lt (k : nat) (a : lin) : bool := forallb (fun n => Nat.ltb n k) (fst a).
Definition x_atoms_lt (k : nat) (X : xst) : bool :=
  forallb (fun x => lin_lt k (xr_lo x) && lin_lt k (xr_hi x)
                    && forallb (fun c => lin_lt k (xc_lo c) && lin_lt k (xc_hi c)) (xr_zs x)) (xs_rs X)
  && forallb (fun p => lin_lt k (fst p) && lin_lt k (snd p)) (xs_le X).
Definition b_atoms_lt (k : nat) (s : bx) : bool :=
  x_atoms_lt k (bxx s)
  && forallb (fun x => lin_lt k (xd_lo x) && lin_lt k (xd_hi x) && lin_lt k (xd_s x)) (bx_d s)
  && forallb (fun w => Nat.ltb (xw_k w) k && lin_lt k (xw_s w) && lin_lt k (xw_a w)) (bx_w s)
  && forallb (fun x => lin_lt k (xn_lo x) && lin_lt k (xn_hi x) && lin_lt k (xn_s x)) (bx_n s).

(* ---------- the step ---------- *)
Fixpoint dfind (G : facts) (F : list (lin * lin)) (lo hi : lin) (ds : list xdata) : option xdata :=
match ds with
| [] => None
| x :: t => if lin_le G F (xd_lo x) lo && lin_le G F hi (xd_hi x) then Some x else dfind G F lo hi t
end.

Definition dwin_region (b : option nat) (o n : Z) (k : nat) : region :=
  mkRegion b o (o + n) o o [mkChunk o (CVal (Z.to_N n) (SOff k 0))].
Definition dwin_ss (ss : sstate) (b : option nat) (o n : Z) (k : nat) : sstate :=
  mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (dwin_region b o n k :: ss_mem ss) (ss_resv ss)
        (mkFacts ((k, mkAF 0 (2 ^ (8 * n) - 1) 0) :: f_atoms (ss_facts ss)) (f_conds (ss_facts ss)) (f_alias (ss_facts ss))).

Inductive bres := BRun (s : bx) | BEcall (s : bx) | BStop (why : stop_reason).

Section st. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.

Definition predictL (ss : sstate) : option (option nat * Z * Z) :=
let G := ss_facts ss in let R := sr_get (ss_regs ss) in
match clookup tbl (ss_pc ss) with
| None => None
| Some wz =>
  match decode_any (Z_to_bv 32 wz) with
  | Some (Load sz _ _ rs1 imm, _) =>
      match addr_of (s_alu2 G ALU_ADD (R rs1) (SLit (bv_signed imm))) with
      | Some (b, off) => Some (b, off, Z.of_nat (nbytes sz)) | None => None end
  | _ => None
  end
end.

Definition plainB (s : bx) : bres :=
match sym_stepE segs tbl (bx_e s) with
| XRun e => BRun (BX e (bx_d s) (bx_w s) (bx_n s) (bx_fl s))
| XEcall e => BEcall (BX e (bx_d s) (bx_w s) (bx_n s) (bx_fl s))
| XStop w => BStop w
end.

Definition sym_stepB (s : bx) : bres :=
let ss := bss s in let X := bxx s in let G := ss_facts ss in
match predictL ss with
| None => plainB s
| Some (b, off, n) =>
  match find_region (ss_mem ss) b off n with
  | Some _ => plainB s
  | None =>
    match dfind G (lf_all G (xs_le X)) (wlin b off) (wlin b (off + n)) (bx_d s) with
    | None => plainB s
    | Some x =>
      let k := fresh s in
      if (0 <? n) && (n <=? 8) && ss_atoms_ltF k ss && b_atoms_lt k s && obase_lt k b then
        match sym_stepX segs tbl (dwin_ss ss b off n k) with
        | SRun ss1 =>
          match ss_mem ss1 with
          | _ :: rest => BRun (BX (SX (strip ss1 rest) X) (bx_d s)
                                  (XW k (xd_d x) (xd_s x) (wlin b off) (Z.to_nat n) :: bx_w s) (bx_n s) (bx_fl s))
          | [] => BStop SR_unsupported
          end
        | SEcall _ => BStop SR_unsupported
        | SStop w => BStop w
        end
      else plainB s
    end
  end
end.

(* ---------- exploring a loop body ---------- *)
Definition add_condB (s : bx) (c : acond) : bx :=
  BX (SX (add_cond (bss s) c) (bxx s)) (bx_d s) (bx_w s) (bx_n s) (bx_fl s).

Fixpoint run_stopsB (fuel : nat) (stops : list Z) (s : bx) : bx * run_status :=
match fuel with
| O => (s, RS_running)
| S f => if existsb (Z.eqb (ss_pc (bss s))) stops then (s, RS_running) else
  match sym_stepB s with
  | BRun s' => run_stopsB f stops s'
  | BEcall s' => (s', RS_ecall)
  | BStop why => (s, RS_stopped why)
  end
end.

Fixpoint exploreB (fuel : nat) (stops : list Z) (d : nat) (s : bx) : option (list bx) :=
match d with
| O => None
| S d' =>
  let br := fun s c a b =>
    match exploreB fuel stops d' (add_condB s (mkAC c a b)), exploreB fuel stops d' (add_condB s (mkAC (neg_bc c) a b)) with
    | Some l1, Some l2 => Some (l1 ++ l2)
    | _, _ => None
    end in
  match sym_stepB s with
  | BRun s1 =>
    match run_stopsB fuel stops s1 with
    | (s2, RS_running) => Some [s2]
    | (s2, RS_stopped (SR_branch c a b)) => br s2 c a b
    | _ => None
    end
  | BStop (SR_branch c a b) => br s c a b
  | _ => None
  end
end.
End st.

(* ---------- covering ---------- *)
Definition E0 : env := mkEnv (fun _ => Z_to_bv 64 0) (fun _ => []).
Fixpoint svc (v : sv) : bool :=
match v with
| SLit _ => true
| SOff _ _ | SData _ _ _ => false
| SAlu _ a b | SAluw _ a b | SMd _ a b | SMdw _ a b | SF2 _ a b => svc a && svc b
| SExt _ _ a | SF1 _ a => svc a
| SF3 _ a b c => svc a && svc b && svc c
end.

Definition ldiff (a x : lin) : option Z :=
match cancel (fst a) (fst x) with ([], []) => Some (snd a - snd x) | _ => None end.
Definition pat_val (pat : list Z) (j : Z) (n : nat) : Z :=
  bytes_le_to_Z (map (fun t => Z_to_bv 8 (nth (Z.to_nat j + t) pat 0)) (seq 0 n)).
Definition wsub1 (d : nat) (s x : lin) (pat : list Z) (w : xword) : list (nat * sv) :=
if Nat.eqb (xw_d w) d && lin_eqb (xw_s w) s then
  match ldiff (xw_a w) x with
  | Some j => if (0 <=? j) && (j + Z.of_nat (xw_n w) <=? Z.of_nat (length pat)) && (xw_n w <=? 8)%nat
              then [(xw_k w, SLit (pat_val pat j (xw_n w)))] else []
  | None => []
  end
else [].
Definition cond_false (sg : ren) (c : acond) : bool :=
let a := subst sg (ac_a c) in let b := subst sg (ac_b c) in
svc a && svc b && negb (branch_taken (ac_c c) (sv_denot E0 a) (sv_denot E0 b)).
(* the pattern does not start at x: some condition is false once the word atoms read at x.. are the pattern's *)
Definition pt_abs (ws : list xword) (cs : list acond) (d : nat) (s x : lin) (pat : list Z) : bool :=
let sg := flat_map (wsub1 d s x pat) ws in existsb (cond_false sg) cs.

Fixpoint zl_eqb (a b : list Z) : bool :=
match a, b with [], [] => true | x :: a', y :: b' => Z.eqb x y && zl_eqb a' b' | _, _ => false end.

Fixpoint ncover (G : facts) (F : list (lin * lin)) (ns : list xnt) (ws : list xword) (d : nat) (s : lin) (pat : list Z)
  (fuel : nat) (cur hi : lin) : bool :=
lin_le G F hi cur ||
match fuel with
| O => false
| S f =>
  existsb (fun n => Nat.eqb (xn_d n) d && lin_eqb (xn_s n) s && zl_eqb (xn_pat n) pat && lin_le G F (xn_lo n) cur
                    && ncover G F ns ws d s pat f (xn_hi n) hi) ns
  || (pt_abs ws (f_conds G) d s cur pat && ncover G F ns ws d s pat f (ladd cur ([], 1)) hi)
end.

Definition dcov (s : ren) (G : facts) (F : list (lin * lin)) (ls : list xdata) (p : xdata) : bool :=
match lsubst G F s (xd_lo p), lsubst G F s (xd_hi p), lsubst G F s (xd_s p) with
| Some lo, Some hi, Some sb =>
  existsb (fun l => Nat.eqb (xd_d l) (xd_d p) && lin_le G F sb (xd_s l) && lin_le G F (xd_s l) sb
                    && lin_le G F (xd_lo l) lo && lin_le G F hi (xd_hi l)) ls
| _, _, _ => false
end.
Definition ncov (s : ren) (G : facts) (F : list (lin * lin)) (L : bx) (p : xnt) : bool :=
match lsubst G F s (xn_lo p), lsubst G F s (xn_hi p), lsubst G F s (xn_s p) with
| Some lo, Some hi, Some sb => ncover G F (bx_n L) (bx_w L) (xn_d p) sb (xn_pat p) 8 lo hi
| _, _, _ => false
end.

Definition bcovers (ps : list nat) (s : ren) (P L : bx) : bool :=
let G := ss_facts (bss L) in let F := lf_all G (xs_le (bxx L)) in
ss_coversA ps s (bss P) (bss L) && x_cov s G (bxx P) (XS (xs_rs (bxx L)) F)
&& forallb (dcov s G F (bx_d L)) (bx_d P) && match bx_w P with [] => true | _ => false end
&& forallb (ncov s G F L) (bx_n P).

(* ---------- measures ---------- *)
Inductive bmeas := BMs (m : meas) | BMl (hi lo : lin).
Definition brank (E : env) (m : bmeas) : nat :=
match m with BMs m => rank E m | BMl hi lo => Z.to_nat (lden E hi - lden E lo) end.
Definition bmeas_dec (G : facts) (F : list (lin * lin)) (s : ren) (m : bmeas) : bool :=
match m with
| BMs m => meas_dec G s m
| BMl hi lo =>
  match lsubst G F s hi, lsubst G F s lo with
  | Some h', Some l' => lin_le G F (ladd (ladd h' lo) ([], 1)) (ladd hi l') && lin_le G F (ladd lo ([], 1)) hi
  | _, _ => false
  end
end.
Definition bmeas_lt (k : nat) (m : bmeas) : bool :=
match m with
| BMs (MDown v) | BMs (MUp v _) => sv_atoms_lt k v
| BMl hi lo => lin_lt k hi && lin_lt k lo
end.

Record loopspecB := LSB {
  lsb_inv : bx; lsb_meas : bmeas; lsb_params : list nat; lsb_depth : nat; lsb_fuel : nat; lsb_stops : list Z }.

Definition back_okB (P : bx) (m : bmeas) (ps : list nat) (L : bx) : bool :=
let s := mk_ren ps (bss P) (bss L) in
let G := ss_facts (bss L) in
bcovers ps s P L && bmeas_dec G (lf_all G (xs_le (bxx L))) s m.

Section lc. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition loop_check_b (ls : loopspecB) : option (list bx) :=
let P := lsb_inv ls in
let pc := ss_pc (bss P) in
if forallb (fun n => Nat.ltb n (bx_fl P)) (lsb_params ls) && bmeas_lt (bx_fl P) (lsb_meas ls) then
match exploreB segs tbl (lsb_fuel ls) (pc :: lsb_stops ls) (lsb_depth ls) P with
| None => None
| Some leaves =>
  if forallb (fun L => if Z.eqb (ss_pc (bss L)) pc then back_okB P (lsb_meas ls) (lsb_params ls) L
                       else existsb (Z.eqb (ss_pc (bss L))) (lsb_stops ls)) leaves
  then Some (List.filter (fun L => negb (Z.eqb (ss_pc (bss L)) pc)) leaves) else None
end
else None.
End lc.
